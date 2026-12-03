"""Recover finite rational GE5 rows for one chosen convex combination."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path
import json,sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'05'))
from finite_rows import lift

def profile(spec,n):
    c=[F(comb(2*i,i),4**i) for i in range(n//2+1)]
    rows=[]
    for num,a,b in spec:
        def coefficient(i):
            return sum(F(x,100)*c[i//2-j] for j,x in enumerate(b if i%2 else a) if j<=i//2)
        rows.append([coefficient(i) for i in range(n+1)])
    return rows

def build(m,nmax):
    spec=json.loads(Path(f'profile_{m}.json').read_text())
    weights=[F(v[0],sum(k[0] for k in spec)) for v in spec]
    profiles=profile(spec,nmax)
    pair=lambda i,j:sum(w*v[i]*v[j] for v,w in zip(profiles,weights))
    outpath=Path(f'finite_m{m}.json')
    out=json.loads(outpath.read_text()) if outpath.exists() else {}
    for n in range(1,nmax+1):
        if str(n) in out: continue
        rhs=([F(1)]+[pair(0,i) for i in range(1,n+1)]+[pair(i,j) for i,j in combinations(range(1,n+1),2)])
        coords=np.array([0]+[1<<i for i in range(1,n+1)]+[(1<<i)|(1<<j) for i,j in combinations(range(1,n+1),2)])[:,None]
        rng=np.random.default_rng(n+391)
        for batch in [8000,35000,150000]:
            if n<=14: masks=2*np.arange(1<<n)+1
            else:
                p=np.array(rhs[1:n+1],float)
                masks=1+np.unique((rng.random((batch,n))<p)@(1<<np.arange(1,n+1)))
            r=sum(masks>>i&masks>>(n-i)&1 for i in range(n+1))
            masks=masks[(r<=3)&(r>=int(n>=m))]
            a=((masks&coords)==coords).astype(np.int8)
            opt=linprog(np.zeros(len(masks)),A_eq=csr_matrix(a),b_eq=np.array(rhs,float),method='highs-ipm',options={'time_limit':40})
            if opt.success:
                sel=np.flatnonzero(opt.x>1e-11)
                ww=lift(a[:,sel],rhs)
                out[n]=[[int(k),int(v)] for k,v in zip(masks[sel],ww) if v]
                outpath.write_text(json.dumps(out,separators=(',',':'))+'\n')
                print(n,'certified',len(out[n]),flush=True)
                break
            print(n,batch,opt.message,flush=True)
            if n<=14: break
if __name__=='__main__':build(*map(int,sys.argv[1:]))
