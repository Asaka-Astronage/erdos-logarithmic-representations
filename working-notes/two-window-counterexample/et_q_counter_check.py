# Independent check of REPORT §2 construction (r_et_main), built from the paper text only.
import numpy as np, sys
from fractions import Fraction
H = 2; q = 3                      # q multiple of 3, > H
M = 48*q
def isprime(n): return n > 1 and all(n % d for d in range(2, int(n**.5)+1))
p = M+1
while not isprime(p): p += 1
C = M*p
mult = int(sys.argv[1]) if len(sys.argv) > 1 else 16
W = ((mult*C + q - 1)//q)*q
N = 8*W; L = 2*W
c = lambda r: 4 if r < q//3 else 1
Y = []
for j in range(2, 8):
    for r in range(q):
        for k in range(c(r)):
            i = (4*(j-2)+k)*q + r
            v = i + M*((i*i) % p)
            assert 0 <= i < 24*q and 0 <= v < C and v % q == r
            Y.append(j*W + v)
Y = np.array(sorted(Y), dtype=np.int64)
X = np.arange(((2*C + q - 1)//q)*q, W - C, q, dtype=np.int64)
assert len(set(Y.tolist())) == len(Y) == 12*q and not set(X.tolist()) & set(Y.tolist())
P = np.sort(np.concatenate([X, Y]))
assert P.max() < N
# short differences
gaps = np.diff(P); BH = int((gaps <= H).sum())  # consecutive gaps suffice for min gap
print('q',q,'p',p,'C',C,'W',W,'N',N,'|X|',len(X),'|Y|',len(Y),'min gap',gaps.min(),'B_H=0' if BH==0 else BH)
assert BH == 0
assert 2*X.max() < L
U = np.zeros(2*N, dtype=np.int64)
s = (X[:, None] + Y[None, :]).ravel(); np.add.at(U, s, 1)
iu = np.triu_indices(len(Y), 1); s2 = (Y[iu[0]] + Y[iu[1]]); np.add.at(U, s2, 1)
print('max U on n>=L:', U[L:].max())
assert U[L:].max() <= 4
def window(a, b):
    u = U[a:b]; n = b - a
    mu = Fraction(int(u.sum()), n); bad = Fraction(int(np.isin(u, [0, 2, 3]).sum()), n)
    return mu, bad
D = Fraction(0)
for a, b in ((L, 2*L), (2*L, 4*L)):
    mu, bad = window(a, b); D += ((2*mu - 4)**2 + 8*bad)
    print('window', a, b, 'mu', float(mu), 'bad frac', float(bad))
D /= 2
print('D =', D, '=', float(D), ' bound 288C/W =', 288*C/W)
assert D <= Fraction(288*C, W)
