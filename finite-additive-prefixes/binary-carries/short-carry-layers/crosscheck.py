"""Independent DIMACS encoding, finite Sidon obstruction and Ruzsa's integer block."""
from collections import Counter
from itertools import combinations, product
from subprocess import run
from carry_census import extremizers, longest


def sat_check(N, K, known):
    # x_i is literal i+1. Pair variables enforce coverage; upper bounds use x_i only.
    clauses = []
    top = N + 1
    for n in range(N+1):
        off = [(i+1, n-i+1) for i in range((n+1)//2)]
        witnesses = []
        for a, b in off:
            top += 1
            clauses.extend([[-top, a], [-top, b]])
            witnesses.append(top)
        mid = n//2+1 if n % 2 == 0 else None
        clauses.append(witnesses + ([mid] if mid else []))
        for pairs in combinations(off, K//2+1):
            clauses.append([-i for pair in pairs for i in pair])
        if mid and K % 2 == 0:
            for pairs in combinations(off, K//2):
                clauses.append([-mid] + [-i for pair in pairs for i in pair])
    for A in known:
        clauses.append([-(i+1) if i in A else i+1 for i in range(N+1)])
    formula = f"p cnf {top} {len(clauses)}\n" + "".join(
        " ".join(map(str, clause)) + " 0\n" for clause in clauses)
    res = run(["kissat", "-q"], input=formula, text=True, capture_output=True)
    assert res.returncode == 20, (N, K, res.returncode, res.stdout[-500:])
    print(f"Kissat UNSAT K={K} N={N} excluded={len(known)}")


def sidon_grid():
    s = 10
    parts = [[(s+1)*(3*i+j+1) for j in range(3)] for i in range(3)]
    targets = {sum(1 << t for t in row) for row in product(*parts)}
    A, old = set(), set()
    for n in sorted(targets):
        j = n.bit_length()-1
        for u in range((1 << (s-2))+1, 1 << (s-1), 2):
            x = u << (j-s)
            y = n-x
            candidates = [2*x, 2*y, n] + [v+a for v in (x, y) for a in A]
            fresh = set(candidates)
            if len(fresh) != len(candidates) or fresh & old or (fresh-{n}) & targets:
                continue
            assert longest(x, y) == s
            A.update((x, y))
            old.update(fresh)
            break
        else:
            raise AssertionError("increase the window")
    r = Counter(x+y for x, y in product(A, repeat=2))
    assert max(r.values()) == 2 and all(r[n] == 2 for n in targets)
    print(f"Sidon endpoint test: {len(targets)} targets, {len(A)} elements, length={s}, max r=2")


def ruzsa_blocks():
    for p in [11, 19, 29, 43, 59]:
        B = {x+2*p*((k*x*x) % p) for x in range(p) for k in (3, 4, 6)}
        R = Counter(a+b for a,b in product(B, repeat=2))
        assert max(R.values()) <= 18
        k = 3
        targets = [n for n in range(p*p) if n.bit_count() == k]
        shortest = [min(longest(a,n-a) for a in B if n-a in B) for n in targets if R[n]]
        print(f"Ruzsa p={p} max_r={max(R.values())} k=3 T={len(targets)} "
              f"covered={len(shortest)} L<=1={sum(v<=1 for v in shortest)}")


if __name__ == "__main__":
    for K,N in [(2,5), (3,12), (4,55), (5,69)]:
        sat_check(N, K, list(extremizers(N, K)))
        sat_check(N+1, K, [])
    sidon_grid()
    ruzsa_blocks()
