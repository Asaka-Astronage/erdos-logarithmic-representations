"""Numerics behind the accompanying proof section 2-4.
(a) Theorem 1: explicit bounds N_1(2) <= ..., N_1(3) <= ... from Rohrbach-type counting + distinct differences.
(b) threshold theta* of the scheme.
(c) checks of the counting inequalities on the extremal witnesses.
(d) explicit version of the two-sided Erdos argument: u0(c) and the bound N_c(2) < u0^2/c."""
import math

def bound_K2():
    # k(k-1)/2 <= N ; lower half s(s-1)/2 <= N/2 ; top t=k-s: t(t+1)/2 <= #pairs with sum > N <= k(k+1)/2 - 1 - N
    best = (0, 0)
    for k in range(1, 2000):
        Nmax = k*(k+1)//2 - 1
        for t in range(0, k+1):
            s = k - t
            lo = max(s*(s-1), k*(k-1)//2)
            hi = Nmax - t*(t+1)//2
            if lo <= hi: best = max(best, (hi, k))
    return best

def bound_K3():
    # distinct differences >= k(k-1)/2-(k-2) <= N ; W <= k(k+1)/2 - 1 - N ; t(t+1)/2 <= W ;
    # lower half: s(s-1)/2-(s-2) <= N/2 (s>=2)
    best = (0, 0)
    for k in range(2, 4000):
        Nmax = k*(k+1)//2 - 1
        for t in range(0, k+1):
            s = k - t
            dl = s*(s-1)//2 - max(s-2, 0)
            lo = max(2*dl, k*(k-1)//2 - (k-2))
            # need N>=lo, N<=Nmax, t(t+1)/2 <= k(k+1)/2-1-N  -> N <= Nmax - t(t+1)/2
            hi = Nmax - t*(t+1)//2
            if lo <= hi: best = max(best, (hi, k))
    return best

print("(a) Theorem 1:  N_1(2) <=", bound_K2(), "   N_1(3) <=", bound_K3(), "  (true values 4, 10)")

# (b) thresholds: two-level scheme (whole + lower half): contradiction iff theta^2 < 4/(2 sqrt2 - 1);
#     full profile scheme (profile_bound.py): contradiction iff theta^2 < 8/pi
print("(b) two-level threshold theta =", math.sqrt(4/(2*math.sqrt(2)-1)), "; profile threshold sqrt(8/pi) =", math.sqrt(8/math.pi),
      "; dense r<=4 sets: 3/2 and 4/sqrt7 =", 4/math.sqrt(7), "; dense r<=6 sets: sqrt3 =", math.sqrt(3))

# (c) checks on witnesses
W = {2: [0,1,3], 3: [0,1,2,5,8], 4: [0,1,2,4,5,7,11,16,19,24,32,40], 5: [0,1,2,3,5,6,11,14,18,24,31,38,45,52]}
NN = {2: 4, 3: 10, 4: 45, 5: 59}
from collections import Counter
for K, A in W.items():
    N = NN[K]; k = len(A)
    diff = Counter(a-b for a in A for b in A if a > b)
    pairs = [(a, b) for i, a in enumerate(A) for b in A[i:]]
    Wst = sum(1 for a, b in pairs if a+b > N)
    rho = Counter(a+b for a, b in pairs)
    print(f"(c) K={K} N={N} k={k} k^2/N={k*k/N:.2f}  distinct diffs={len(diff)} of {k*(k-1)//2} (max mult {max(diff.values())})"
          f"  pairs>N: {Wst}  excess below N: {sum(v-1 for m,v in rho.items() if m<=N)}  |A cap [0,N/2]|={sum(1 for a in A if a<=N/2)}")

# (d) explicit Erdos argument, L=u:  [sqrt(u/(2c))(ln u - 1.07) - 3]^2 <= (8u+2)(ln u + 1) must hold if N >= u^2/c
def u0(c):
    lo = 16.0*c - 5
    x = max(lo, 2.0)          # x = ln u
    f = lambda x: (math.sqrt(math.exp(x)/(2*c))*(x-1.07) - 3)**2 - (8*math.exp(x)+2)*(x+1)
    while f(x) <= 0: x += 0.01
    return x
for c in (1, 2, 3, 4, 6, 8):
    x = u0(c)
    print(f"(d) c={c}: inequality fails for ln u >= {x:.2f}  => N_c(2) < e^{2*x:.1f}/c   (SAT value: {dict([(1,4),(2,6),(3,8),(4,13),(6,15),(8,20)])[c]})")
