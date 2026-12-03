# Test for approach 3: (i) the "wall at 8" from second-order information only;
# (ii) size of degenerate (coincidence) contributions to higher moments on toy data.
import json, math
# (i) support {2,4,...,K} (ordered r off the diagonal set 2A), mean lam, variance >= 2*lam (Poisson-type floor).
# max variance with support in [2,K] and mean lam is (K-lam)(lam-2). Feasible iff exists lam with (K-lam)(lam-2) >= 2 lam.
for K in range(4, 13):
    best = max(((K - l) * (l - 2) - 2 * l, l) for l in [2 + i / 1000 for i in range(0, 1000 * (K - 2) + 1)])
    print(f"K={K}: max over lam of (K-lam)(lam-2)-2lam = {best[0]:.4f} at lam={best[1]:.3f} -> {'feasible' if best[0] >= -1e-9 else 'infeasible'}")
# (ii) on the greedy basis: Fano factor of r over windows, and factorial moments of X = floor(r/2) vs Poisson
N, A = json.loads(open("greedy_32768.json").read())
S = set(A)
def r(n): return sum(1 for a in A if a <= n and (n - a) in S)
for lo, hi in [(N // 8, N // 4), (N // 4, N // 2), (N // 2, N)]:
    xs = [r(n) // 2 for n in range(lo, hi)]
    m = sum(xs) / len(xs)
    f2 = sum(x * (x - 1) for x in xs) / len(xs)
    f3 = sum(x * (x - 1) * (x - 2) for x in xs) / len(xs)
    f4 = sum(x * (x - 1) * (x - 2) * (x - 3) for x in xs) / len(xs)
    print(f"window [{lo},{hi}): mean X={m:.3f}, E(X)_2/m^2={f2/m**2:.3f}, E(X)_3/m^3={f3/m**3:.3f}, E(X)_4/m^4={f4/m**4:.3f}, max X={max(xs)}, frac X=0: {xs.count(0)/len(xs):.3f}")
# energies: E_2 = sum r^2 with trivial part 2|A|^2, E_3 (3-fold sums) with trivial part 6|A|^3
from collections import Counter
for cut in [2048, 8192, 32768]:
    B = [a for a in A if a <= cut]
    r2 = Counter(a + b for a in B for b in B)
    E2 = sum(v * v for v in r2.values())
    r3 = Counter()
    for s, v in r2.items():
        for c in B: r3[s + c] += v
    E3 = sum(v * v for v in r3.values())
    print(f"cut={cut}: |B|={len(B)}, E2={E2}, trivial 2|B|^2={2*len(B)**2} (share {2*len(B)**2/E2:.3f}); E3={E3}, trivial 6|B|^3={6*len(B)**3} (share {6*len(B)**3/E3:.4f})")
