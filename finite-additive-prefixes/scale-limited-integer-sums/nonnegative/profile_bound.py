"""Theorem 1 (profile form).  If every A in the class satisfies a_i >= m_i (i-th smallest element, i=1,2,..),
then covering [1,N] needs  P(N) := #{1<=i<=j : m_i+m_j in [1,N]} >= N.
K=2 (Sidon):       m_i = i(i-1)/2                 (distinct positive differences of the first i elements lie in [1,a_i])
K=3 (weak Sidon):  m_i = i(i-1)/2 - max(i-2,0)    (at most i-2 coincidences = 3-APs, one per midpoint)
Prints the largest N with P(N) >= N  (= proven upper bound for N_1(K)); also checks m_i <= a_i on the DFS witnesses
and the continuum threshold sqrt(8/pi)."""
import math
def bound(m, lim=5000):
    last = 0
    ms = [m(i) for i in range(1, 400)]
    for N in range(1, lim):
        P = 0
        for i, a in enumerate(ms):
            if 2*a > N: break
            for b in ms[i:]:
                if a+b > N: break
                if a+b >= 1: P += 1
        if P >= N: last = N
    return last
m2 = lambda i: i*(i-1)//2
m3 = lambda i: i*(i-1)//2 - max(i-2, 0)
print("K=2: N_1(2) <=", bound(m2), "(true 4)")
print("K=3: N_1(3) <=", bound(m3), "(true 10)")
W = {2: [0,1,3], 3: [0,1,2,5,8]}
for K, A in W.items():
    m = m2 if K == 2 else m3
    print(f"  check K={K}: a_i >= m_i :", all(a >= m(i+1) for i, a in enumerate(A)), [m(i+1) for i in range(len(A))], A)
print("continuum threshold: theta^2*pi/8 >= 1  <=>  theta >=", math.sqrt(8/math.pi))
# what the profile count says for the K=4,5 witnesses: |A cap [0,x]|/sqrt(x) along the witness
for K, A, N in ((4, [0,1,2,4,5,7,11,16,19,24,32,40], 45), (5, [0,1,2,3,5,6,11,14,18,24,31,38,45,52], 59)):
    print(f"  K={K} witness: max_i i/sqrt(a_i) (i>=4) = {max((i+1)/math.sqrt(a) for i, a in enumerate(A) if i >= 3):.3f};  |A|/sqrt(N) = {len(A)/math.sqrt(N):.3f}")
