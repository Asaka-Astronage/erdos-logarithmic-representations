"""Find finite target laws for prescribed moments on sampled admissible columns."""
import json
from fractions import Fraction as F
from itertools import combinations
from math import comb, lcm
from pathlib import Path
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
sys.path.insert(0,str(Path(__file__).resolve().parent.parent / "02"))
from exact_laws import basic_solution

def profile(n,d=3):
    c=[F(comb(2*j,j),4**j) for j in range(max(n,d)+1)]
    o=([F(x,100) for x in (41,19,11,5,24)] if d==0 else [x/sum(c[:d+1]) for x in c[:d+1]])
    return [c[i//2] if i%2==0 else sum(c[i//2-j]*v for j,v in enumerate(o) if 2*j<=i) for i in range(n+1)]

def fit(p, targets, M, seed=1, K=3):
    n=len(p)-1
    coords=[0]+[1<<i for i in range(n)]+[(1<<i)+(1<<j) for i,j in combinations(range(n),2)]
    rhs=[F(1)]+p[1:]+[p[i]*p[j] for i,j in combinations(range(1,n+1),2)]
    rng=np.random.default_rng(seed)
    for batch in [3500,20000,85000]:
        if n<=14: masks=np.arange(1<<n)
        else:
            bits=rng.random((batch,n))<np.array(p[1:],float)
            masks=np.unique(bits@(1<<np.arange(n)))
        for s in targets:
            bit=lambda i:(masks>>(i-1))&1
            cnt=2*bit(s)
            for i in range(1,(s+1)//2):
                cnt+=2*(bit(i)&bit(s-i))
            if s%2==0: cnt+=bit(s//2)
            masks=masks[(cnt<=K)&(cnt>=int(s>=M))]
        if not len(masks): return
        A=(np.bitwise_and.outer(coords,masks)==np.array(coords)[:,None]).astype(np.int8)
        lp=linprog(np.zeros(len(masks)),A_eq=csr_matrix(A),b_eq=np.array(rhs,float),bounds=(0,None),method='highs')
        if lp.success:
            sel=lp.x>1e-10
            B=A[:,sel]
            den=lcm(*(v.denominator for v in rhs))
            weights=basic_solution(B.astype(object), np.array([int(v*den) for v in rhs],dtype=object))
            total=lcm(*(v.denominator for v in weights))
            nums=[int(v*total) for v in weights]
            assert min(nums)>=0
            return [[int(mask),w] for mask,w in zip(masks[sel],nums) if w]
        if n<=14: break

if __name__=='__main__':
    d,M,stop=map(int,sys.argv[1:4])
    path=Path(f'finite_{d}_{M}.json')
    cert=json.loads(path.read_text()) if path.exists() else {}
    for n in range(1,stop+1):
        if str(n) in cert: continue
        w=fit(profile(n,d),[n],M)
        print(n,'YES' if w else '?',flush=True)
        if w:
            cert[str(n)]=w
            path.write_text(json.dumps(cert,separators=(',',':'))+'\n')
