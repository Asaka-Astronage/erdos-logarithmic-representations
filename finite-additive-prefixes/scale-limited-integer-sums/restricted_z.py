"""Finite analogue of 'c-restricted' bases of Z (Nesetril-Serra 2004, Section 4, Problem 3).
N_c(K) := max N such that there is A subset of Z with
  (cover)  every n in [1,N] has x,y in A, x+y=n, -(c-1)n <= x <= y <= c n      (max(|x|,|y|) <= c n)
  (bound)  ordered r_A(m) <= K for EVERY integer m (all sums of A, A inside [-(c-1)N, cN]).
c = 1 forces x,y >= 0 and is the usual prefix problem on [1,N] (with 0 not required as a target).
mode 'pos'  : as above.
mode 'sym'  : additionally every n in [-N,-1] is covered by the mirrored condition (A inside [-cN, cN]).
kissat via DIMACS; each SAT answer is re-verified by brute force."""
import subprocess, sys, tempfile, os, time
from fractions import Fraction

class CNF:
    def __init__(s): s.n = 0; s.cl = []
    def v(s): s.n += 1; return s.n
    def add(s, c): s.cl.append(c)

def atmost(cnf, lits, t, guard=None):
    """(guard ->) sum(lits) <= t, sequential counter"""
    g = [] if guard is None else [-guard]
    if t >= len(lits): return
    if t == 0:
        for l in lits: cnf.add(g + [-l])
        return
    n = len(lits)
    S = [[cnf.v() for j in range(t)] for i in range(n)]
    cnf.add([-lits[0], S[0][0]])
    for i in range(1, n):
        cnf.add([-lits[i], S[i][0]]); cnf.add([-S[i-1][0], S[i][0]])
        for j in range(1, t):
            cnf.add([-lits[i], -S[i-1][j-1], S[i][j]]); cnf.add([-S[i-1][j], S[i][j]])
        cnf.add(g + [-lits[i], -S[i-1][t-1]])

def ordered_r(A):
    from collections import Counter
    c = Counter()
    for a in A:
        for b in A: c[a+b] += 1
    return c

def verify(A, N, K, c, mode):
    As = set(A); r = ordered_r(A)
    assert max(r.values()) <= K, "bound"
    def cov(n):
        s = 1 if n > 0 else -1; m = abs(n)
        lo = -((c-1)*m); hi = c*m
        for x in A:
            xx = s*x
            if lo <= xx <= hi:
                yy = m - xx
                if lo <= yy <= hi and s*yy in As: return True
        return False
    for n in range(1, N+1):
        assert cov(n), ("cover", n)
        if mode == 'sym': assert cov(-n), ("cover", -n)
    return True

def solve(N, K, c, mode='pos', timeout=None):
    cnf = CNF()
    lo = -c*N if mode == 'sym' else -int((c-1)*N)
    hi = int(c*N)
    x = {v: cnf.v() for v in range(lo, hi+1)}
    pair = {}
    def P(a, b):
        if a == b: return x[a]
        if a > b: a, b = b, a
        if (a, b) not in pair:
            y = cnf.v(); pair[(a, b)] = y
            cnf.add([-y, x[a]]); cnf.add([-y, x[b]]); cnf.add([y, -x[a], -x[b]])
        return pair[(a, b)]
    # bound for every sum m
    for m in range(2*lo, 2*hi+1):
        off = []
        for a in range(max(lo, m-hi), hi+1):
            b = m - a
            if b <= a: break
            off.append(P(a, b))
        a = max(lo, m-hi)
        off = [P(a, m-a) for a in range(max(lo, m-hi), (m+1)//2 if m % 2 else m//2) if a < m-a and m-a <= hi]
        diag = x[m//2] if m % 2 == 0 and lo <= m//2 <= hi else None
        if K % 2 == 1:
            atmost(cnf, off, (K-1)//2)
        else:
            atmost(cnf, off, K//2)
            if diag is not None: atmost(cnf, off, K//2 - 1, guard=diag)
    # coverage
    def cover_clause(n):
        s = 1 if n > 0 else -1; m = abs(n)
        l2 = -int((c-1)*m); h2 = int(c*m)
        cl = []
        for xx in range(l2, m//2 + 1):
            yy = m - xx
            if yy > h2: continue
            cl.append(P(s*xx, s*yy))
        cnf.add(cl)
    for n in range(1, N+1):
        cover_clause(n)
        if mode == 'sym': cover_clause(-n)
    with tempfile.NamedTemporaryFile('w', suffix='.cnf', delete=False) as f:
        f.write(f"p cnf {cnf.n} {len(cnf.cl)}\n")
        for cl in cnf.cl: f.write(" ".join(map(str, cl)) + " 0\n")
        fn = f.name
    cmd = ["kissat", "-q"] + ([f"--time={timeout}"] if timeout else []) + [fn]
    r = subprocess.run(cmd, capture_output=True, text=True)
    os.unlink(fn)
    if r.returncode == 10:
        vals = set(int(t) for line in r.stdout.splitlines() if line.startswith('v') for t in line.split()[1:])
        A = [v for v in range(lo, hi+1) if x[v] in vals]
        verify(A, N, K, c, mode)
        return A
    if r.returncode == 20: return None
    return 'timeout'

if __name__ == "__main__":
    K = int(sys.argv[1]); c = int(sys.argv[2]); mode = sys.argv[3]
    Nmax = int(sys.argv[4]); tmo = int(sys.argv[5]) if len(sys.argv) > 5 else 300
    start = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    best = None
    for N in range(start, Nmax+1):
        t = time.time(); A = solve(N, K, c, mode, tmo); dt = time.time()-t
        if A is None:
            print(f"K={K} c={c} {mode} N={N}: UNSAT ({dt:.1f}s)  => N_c(K) = {N-1}", flush=True); break
        if A == 'timeout':
            print(f"K={K} c={c} {mode} N={N}: TIMEOUT ({dt:.1f}s)", flush=True); break
        best = A
        print(f"K={K} c={c} {mode} N={N}: SAT ({dt:.1f}s) |A|={len(A)} A={A}", flush=True)
