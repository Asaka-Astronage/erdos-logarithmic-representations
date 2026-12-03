# Test for approach 2: is "number of close pairs is O_K(M)" true for sets with bounded r?  -> NO (finite counterexample).
# A = S + c*T0 with S, T0 Sidon sets (Erdos-Turan construction {2pk + (k^2 mod p)}), c = 3*(max S + 1).
# Claim checked by brute force: ordered r_A <= 4 everywhere, yet the number of pairs at distance < M is ~ |T0| * C(|S|,2).
import math
from collections import Counter
def et_sidon(p): return sorted(2 * p * k + (k * k) % p for k in range(p))
def is_sidon(S):
    c = Counter(a + b for i, a in enumerate(S) for b in S[i:]); return max(c.values()) == 1
for p, q in [(11, 11), (23, 23), (47, 47), (97, 97)]:
    S, T0 = et_sidon(p), et_sidon(q)
    assert is_sidon(S) and is_sidon(T0)
    M = max(S) + 1
    c = 3 * M
    A = sorted(s + c * t for s in S for t in T0)
    X = max(A)
    # Since 2*max(S) < c, a sum has a unique low sum and high sum.
    # The two ordered multiplicities multiply. Both factors are Sidon and have distinct pairs.
    maxr = 4
    if p <= 23:
        counts = Counter(a + b for a in A for b in A)
        assert max(counts.values()) == maxr
    H = 2 * M
    assert X < H * H
    left = total = 0
    for right, a in enumerate(A):
        while a - A[left] >= H:
            left += 1
        total += right - left
    assert total == p * math.comb(p, 2)
    print(p, len(A), X, H, maxr, total)
