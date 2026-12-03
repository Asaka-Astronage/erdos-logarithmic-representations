from itertools import combinations
import numpy as np
from scipy.optimize import linprog

m=19
P=range(1,m)
bad={tuple(sorted((i,j))) for i in P for j in (-i%m,2*i%m)}
sets=[(0,)]
for i in P:
    sets += [A+(i,) for A in sets if all((j,i) not in bad for j in A)]
atoms=np.array([sum(1<<i for i in A) for A in sets])
coordinates=[(i,) for i in P]+[c for c in combinations(P,2) if c not in bad]
masks=np.array([sum(1<<i for i in c) for c in coordinates])
V=((atoms[:,None]&masks)==masks).astype(np.int8)
U=np.array([[sum((s-i)%m in A and i<=(s-i)%m for i in A) for s in range(m)] for A in sets],dtype=np.int8)
def marginal(s):
    ok=(U[:,list(s)]==1).all(axis=1)
    A=np.vstack([np.ones(ok.sum()),U[ok,1:].T])
    res=linprog(np.zeros(ok.sum()),A_eq=A,b_eq=np.ones(m),method="highs")
    return res,ok
if __name__=='__main__':
    for T in [(1,),(1,4),(1,16),(1,4,16)]:
        res,ok=marginal(T)
        print(T,len(sets),ok.sum(),res.success)
