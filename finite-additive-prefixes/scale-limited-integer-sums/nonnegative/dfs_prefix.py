"""Exhaustive DFS for N_1(K) (c=1): A subset of N_0, ordered r_A(m) <= K for ALL m, every n in [1,N] in A+A.
Independent of the SAT script (checks the UNSAT side by exhaustion). Also counts the extremal witnesses
(A cap [0,N] at N = N_1(K)) and the distinct lower halves A cap [0,N/2]  -> rigidity data.
usage: python3 dfs_prefix.py K [time_limit_sec]"""
import sys, time
K = int(sys.argv[1]); TL = float(sys.argv[2]) if len(sys.argv) > 2 else 1e9
LIM = 400
r = [0]*(2*LIM+2)
A = [0]; r[0] = 1
best = 0; sols = []; nodes = 0; t0 = time.time(); aborted = False

def rec(n):
    """all of [1,n-1] covered, elements < n decided; decide n"""
    global best, sols, nodes, aborted
    nodes += 1
    if nodes % 200000 == 0 and time.time()-t0 > TL: aborted = True
    if aborted: return
    if n-1 > best: best = n-1; sols = []
    if n-1 == best: sols.append(tuple(A))
    # option 1: n not in A (needs r[n] >= 1 already)
    if r[n] >= 1:
        rec(n+1)
    # option 2: n in A
    ok = r[2*n] + 1 <= K and all(r[n+a] + 2 <= K for a in A)
    if ok:
        for a in A: r[n+a] += 2
        r[2*n] += 1; A.append(n)
        rec(n+1)
        A.pop(); r[2*n] -= 1
        for a in A: r[n+a] -= 2

sys.setrecursionlimit(10000)
rec(1)
print(f"K={K}: N_1(K) {'>=' if aborted else '='} {best}   nodes={nodes} time={time.time()-t0:.1f}s aborted={aborted}")
print(f"  witnesses A cap [0,N] at N={best}: {len(sols)}")
half = sorted(set(tuple(a for a in s if a <= best//2) for s in sols))
print(f"  distinct lower halves A cap [0,N/2]: {len(half)}")
for h in half[:12]: print("   ", list(h))
for s in sols[:6]: print("  e.g.", list(s))
