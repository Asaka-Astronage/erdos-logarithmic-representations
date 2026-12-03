# Greedy low-multiplicity basis of N_0 (toy data for the experiments; NOT a bounded basis).
# When n is uncovered, add a = n - b (b in A, a not in A) minimizing (new max r, number of new collisions).
import numpy as np, sys, json
N = int(sys.argv[1]) if len(sys.argv) > 1 else 1 << 15
LIM = 2 * N + 2
r = np.zeros(LIM, dtype=np.int32)      # ordered representation counts
inA = np.zeros(LIM, dtype=bool)
A = []
def add(a):
    idx = np.array(A, dtype=np.int64) + a
    r[idx] += 2
    r[2 * a] += 1
    A.append(a); inA[a] = True
add(0)
for n in range(1, N + 1):
    if r[n] > 0: continue
    arrA = np.array(A, dtype=np.int64)
    best = None
    for b in A:
        a = n - b
        if a < 0 or inA[a]: continue
        idx = arrA + a
        idx = idx[idx <= N]            # only care about targets up to N
        newmax = int((r[idx] + 2).max()) if len(idx) else 0
        coll = int((r[idx] > 0).sum())
        key = (newmax, coll, -a)
        if best is None or key < best[0]: best = (key, a)
    add(best[1])
A.sort()
print("N", N, "|A|", len(A), "|A|/sqrt(N)", len(A) / N ** 0.5, "max r on [0,N]", int(r[:N + 1].max()), "min", int(r[:N + 1].min()))
with open(f"greedy_{N}.json", "w") as out:
    json.dump([N, list(map(int, A))], out)
