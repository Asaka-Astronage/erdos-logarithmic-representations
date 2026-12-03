"""Search the discrete terminal phases. Finite witnesses are checked separately."""
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
import json
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import block_diag, csc_matrix, hstack, vstack


def reps(mask,n):
    return sum((mask>>a)&(mask>>(n-a))&1 for a in range(n+1))


def terminals(n,anchor):
    out=set()
    for u in range(n):
        elig=sum(1<<j for j in range(1,n) if 4*n<5*(j*(2*u+anchor)%(2*n))<6*n)
        a=elig
        while True:
            full=a|1|(anchor<<n)
            if reps(full,n)==2:
                out.add(full)
            if not a: break
            a=(a-1)&elig
    return sorted(out)


def run(n,anchor):
    last=terminals(n,anchor)
    if not last:return
    best=n+1
    for a in last:
        v=[reps(a,s) for s in range(1,n+1)]
        if max(v)<=3:best=min(best,1+max((s for s,t in enumerate(v,1) if not t),default=0))
    print(n,anchor,'last',len(last),'first integer start',best,flush=True)
    feats=[1<<i for i in range(1,n+1)]+[(1<<i)|(1<<j) for i,j in combinations(range(1,n+1),2)]
    feats=[f for f in feats if any(a&f==f for a in last)]
    at=[1]
    laws=[]
    for s in range(1,n):
        v=1<<s
        allowed=1|sum(1<<i for i in range(1,s) if v|(1<<i) in feats)
        if v in feats: at += [a|v for a in at if a&~allowed==0]
        laws.append([a for a in at if reps(a,s)<=3])
    laws.append(last)
    for start in [min(best-1,n),min(best,n)]:
        if start<1: continue
        blocks=[];links=[];rows=[];rhs=[]
        for s,ats in enumerate(laws,1):
            aa=np.array([a for a in ats if s<start or reps(a,s)>0],dtype=np.int64)
            if not len(aa):break
            coords=[0]+[f for f in feats if f<1<<(s+1)]
            q=np.array(coords)[:,None]
            blocks.append(csc_matrix(((aa&q)==q).astype(np.int8)))
            link=np.zeros((len(coords),len(feats)),dtype=np.int8)
            for k,f in enumerate(coords[1:],1):link[k,feats.index(f)]=-1
            links.append(csc_matrix(link));rows.append(aa);rhs.extend([1]+[0]*(len(q)-1))
        if len(rows)<n:continue
        mat=hstack([vstack(links),block_diag(blocks)],format='csc')
        res=linprog(np.zeros(mat.shape[1]),A_eq=mat,b_eq=rhs,method='highs-ds',options={'time_limit':25})
        print('start',start,mat.shape,res.status,flush=True)
        if not res.success:continue
        off=len(feats);out=[]
        for aa in rows:
            raw=res.x[off:off+len(aa)];off+=len(aa)
            weights=[(int(a),Fraction(float(v)).limit_denominator(10000000)) for a,v in zip(aa,raw) if v>1e-10]
            den=lcm(*(w.denominator for a,w in weights))
            out.append([[a,int(den*w)] for a,w in weights])
        data=dict(N=n,M=start,anchor=anchor,integer_start=best,rows=out)
        Path(f'phase{n}_{anchor}.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
        break

if __name__=='__main__':
    for item in sys.argv[1:]:
        run(*map(int,item.split(',')))
