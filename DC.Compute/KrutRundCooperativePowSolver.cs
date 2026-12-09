using System.Buffers.Text;
using System.Diagnostics;
using System.Runtime.ExceptionServices;
using System.Security.Cryptography;
using System.Text;

namespace DC.Compute;

public sealed class KrutRundCooperativePowSolver : IPowSolver
{
    public const int TaskCount = PowSolver.TaskCount;
    public const int MaximumDifficultyBits = PowSolver.MaximumDifficultyBits;
    public const int MaximumWorkers = PowSolver.MaximumWorkers;

   
    private const int PollInterval = 256;
   
    private const int FlushInterval = 8192;

    public Task<PowResult> SolveAsync(string seed, int difficultyBits, int workerCount,
        IProgress<PowProgress>? progress, CancellationToken cancellationToken, PowTelemetry? telemetry = null)
    {
        if (seed is null || seed.Length != 6 || seed.Any(character => character is < '0' or > '9'))
            throw new ArgumentException("The seed must contain exactly six decimal digits (0–9).", nameof(seed));
        if (difficultyBits is < 1 or > MaximumDifficultyBits)
            throw new ArgumentOutOfRangeException(nameof(difficultyBits), "Difficulty must be between 1 and 24 bits.");
        if (workerCount is < 1 or > MaximumWorkers)
            throw new ArgumentOutOfRangeException(nameof(workerCount), "Worker count must be between 1 and 100.");

        cancellationToken.ThrowIfCancellationRequested();
        return Task.Run(() => Run(seed, difficultyBits, workerCount, progress, cancellationToken, telemetry),
            cancellationToken);
    }

    private static PowResult Run(string seed, int difficultyBits, int workerCount,
        IProgress<PowProgress>? progress, CancellationToken cancellationToken, PowTelemetry? telemetry)
    {
        var solutions = new PowSolution[TaskCount];
        var state = new SharedState();
        long totalAttempts = 0;
        int completed = 0;

        var elapsed = Stopwatch.StartNew();
        telemetry?.Start();

        var workers = new Thread[workerCount];
        for (int lane = 1; lane < workerCount; lane++)
        {
            int workerLane = lane;
            workers[lane] = new Thread(() => WorkerLoop(workerLane, workerCount, seed, difficultyBits,
                solutions, state, progress, cancellationToken, telemetry, ref totalAttempts, ref completed))
            {
                IsBackground = true,
                Name = $"PoW worker {workerLane}"
            };
            workers[lane].Start();
        }

      
        WorkerLoop(0, workerCount, seed, difficultyBits, solutions, state, progress, cancellationToken,
            telemetry, ref totalAttempts, ref completed);

        for (int lane = 1; lane < workerCount; lane++) workers[lane].Join();
        elapsed.Stop();
        telemetry?.Finish();

        if (state.Failure is { } failure) ExceptionDispatchInfo.Capture(failure).Throw();
        cancellationToken.ThrowIfCancellationRequested();

        return new PowResult(Array.AsReadOnly(solutions), elapsed.Elapsed, completed, workerCount, totalAttempts);
    }

    private sealed class SharedState
    {
       
        public int MaxSolved = -1;
  
        public int Stopped;
        public Exception? Failure;
      
        public readonly int[] Claimed = new int[TaskCount];

        public void MarkSolved(int taskId)
        {
            int current = Volatile.Read(ref MaxSolved);
            while (taskId > current)
            {
                int seen = Interlocked.CompareExchange(ref MaxSolved, taskId, current);
                if (seen == current) return;
                current = seen;
            }
        }

        public void Fail(Exception exception)
        {
            Interlocked.CompareExchange(ref Failure, exception, null);
            Volatile.Write(ref Stopped, 1);
        }
    }

    private static void WorkerLoop(int lane, int workerCount, string seed, int difficultyBits,
        PowSolution[] solutions, SharedState state, IProgress<PowProgress>? progress,
        CancellationToken cancellationToken, PowTelemetry? telemetry, ref long totalAttempts, ref int completed)
    {
        byte[] hash = new byte[32];
        byte[] message = new byte[64];
        try
        {
            using IncrementalHash sha = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
            for (int taskId = 0; taskId < TaskCount; taskId++)
            {
                if (cancellationToken.IsCancellationRequested || Volatile.Read(ref state.Stopped) != 0) break;
                if (Volatile.Read(ref state.MaxSolved) >= taskId) continue;   // somebody already solved it

                int prefixLength = BuildPrefix(message, seed, taskId);

                int telemetryLane = telemetry?.BeginWork(taskId, lane) ?? -1;
                long pending = 0;
                try
                {
                    if (lane == 0)
                        progress?.Report(new PowProgress(taskId, null,
                            Volatile.Read(ref completed), Interlocked.Read(ref totalAttempts)));

                    ulong nonce = (ulong)lane;
                    ulong stride = (ulong)workerCount;
                    bool found = false;
                    ulong foundNonce = 0;

                    for (; ; nonce += stride)
                    {
                        Utf8Formatter.TryFormat(nonce, message.AsSpan(prefixLength), out int digits);
                        sha.AppendData(message.AsSpan(0, prefixLength + digits));
                        sha.GetHashAndReset(hash);
                        pending++;

                        if (HasLeadingZeroBits(hash, difficultyBits))
                        {
                            found = true;
                            foundNonce = nonce;
                            break;
                        }

                        if ((pending & (PollInterval - 1)) == 0)
                        {
                            if (Volatile.Read(ref state.MaxSolved) >= taskId
                                || cancellationToken.IsCancellationRequested
                                || Volatile.Read(ref state.Stopped) != 0)
                                break;
                        }

                        if ((pending & (FlushInterval - 1)) == 0)
                        {
                            Interlocked.Add(ref totalAttempts, pending);
                            telemetry?.AddAttempts(telemetryLane, taskId, pending);
                            pending = 0;
                        }
                    }

                    if (pending > 0)
                    {
                        Interlocked.Add(ref totalAttempts, pending);
                        telemetry?.AddAttempts(telemetryLane, taskId, pending);
                    }

                    if (found && Interlocked.CompareExchange(ref state.Claimed[taskId], 1, 0) == 0)
                    {
                        var solution = new PowSolution(taskId, foundNonce);
                        solutions[taskId] = solution;
                        telemetry?.Solved(taskId);
                        state.MarkSolved(taskId);
                        int done = Interlocked.Increment(ref completed);
                        progress?.Report(new PowProgress(taskId, solution, done,
                            Interlocked.Read(ref totalAttempts)));
                    }
                }
                finally
                {
                    telemetry?.EndWork(telemetryLane);
                }

                if (cancellationToken.IsCancellationRequested || Volatile.Read(ref state.Stopped) != 0) break;
            }
        }
        catch (Exception exception) when (exception is not OperationCanceledException)
        {
            state.Fail(exception);
        }
    }

    private static int BuildPrefix(byte[] buffer, string seed, int taskId)
    {
        string prefix = FormattableString.Invariant($"BSU-POW-1|{seed}|{taskId}|");
        return Encoding.UTF8.GetBytes(prefix, buffer);
    }

    private static bool HasLeadingZeroBits(ReadOnlySpan<byte> hash, int difficultyBits)
    {
        int completeBytes = difficultyBits / 8;
        for (int index = 0; index < completeBytes; index++)
            if (hash[index] != 0) return false;
        int remainingBits = difficultyBits % 8;
        return remainingBits == 0 || (hash[completeBytes] >> (8 - remainingBits)) == 0;
    }
}
