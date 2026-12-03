"""Width profile of the DFS tree for N_1(K): c_K(n) = number of sets B subset [0,n] with ordered r_B <= K on all sums
and [1,n] subset B+B  (n in B or not decided).  N_1(K) = last n with c_K(n) > 0.  usage: python3 dfs_profile.py K"""
import sys
K = int(sys.argv[1]); LIM = 400
r = [0]*(2*LIM+2); A = [0]; r[0] = 1; prof = {}
def rec(n):
    # here [1,n-1] covered by A (elements <= n-1)
    prof[n-1] = prof.get(n-1, 0) + 1
    if r[n] >= 1: rec(n+1)
    if r[2*n] + 1 <= K and all(r[n+a] + 2 <= K for a in A):
        for a in A: r[n+a] += 2
        r[2*n] += 1; A.append(n); rec(n+1); A.pop(); r[2*n] -= 1
        for a in A: r[n+a] -= 2
sys.setrecursionlimit(10000); rec(1)
ks = sorted(prof); print(f"K={K}: N_1={ks[-1]}, total nodes={sum(prof.values())}, max width={max(prof.values())} at n={max(prof, key=prof.get)}")
print("  n:width  " + " ".join(f"{n}:{prof[n]}" for n in ks))
