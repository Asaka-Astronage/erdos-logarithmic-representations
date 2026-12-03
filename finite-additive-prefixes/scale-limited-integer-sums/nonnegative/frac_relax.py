"""Fractional relaxation of the toy (weights w_a in [0,1] instead of 0/1).
conv(n) = sum_{a+b=n} w_a w_b ;  rho_w(n) = (conv(n) - w_{n/2}^2)/2 + w_{n/2}  (unordered count, exact for 0/1 weights)
                                 r_w(n)   =  conv(n) - w_{n/2}^2 + w_{n/2}      (ordered count,  exact for 0/1 weights)
Closed form: f(x) = sqrt((1+x)/(1-x)) = (1+x)(1-x^2)^(-1/2), i.e. w_{2j} = w_{2j+1} = binom(2j,j)/4^j.
Then f^2 = 1 + 2x/(1-x): conv(0)=1, conv(n)=2 for n>=1, so rho_w >= 1 and r_w <= 2 + 1/4 for every n.
This script only checks the identity numerically; the proof is the generating-function line above."""
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
w = [0.0]*(N+1); c = 1.0
for j in range(N//2 + 1):
    if 2*j <= N: w[2*j] = c
    if 2*j+1 <= N: w[2*j+1] = c
    c *= (2*j+1)/(2*j+2)
assert all(0 <= x <= 1 for x in w)
def stats(n):
    conv = sum(w[a]*w[n-a] for a in range(max(0, n-N), min(n, N)+1))
    d = w[n//2] if n % 2 == 0 and n//2 <= N else 0.0
    return conv, (conv - d*d)/2 + d, conv - d*d + d
lo = min(stats(n)[1] for n in range(1, N+1)); hi = max(stats(n)[2] for n in range(0, 2*N+1))
dev = max(abs(stats(n)[0]-2) for n in range(1, N+1))
print(f"N={N}: max|conv-2| on [1,N] = {dev:.2e};  min rho_w on [1,N] = {lo:.6f};  max r_w over all sums = {hi:.6f};"
      f"  sum w = {sum(w):.2f}, (sum w)^2/N = {sum(w)**2/N:.4f}  (8/pi = 2.5465)")
