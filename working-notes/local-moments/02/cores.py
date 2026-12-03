"""Find target and moment deletion cores. HiGHS is used only for discovery."""
from functools import lru_cache
from fractions import Fraction
from math import lcm
from pathlib import Path
import json
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, eye

def write(name, obj):
    Path(name).write_text(json.dumps(obj, separators=(',', ':')) + '\n')

def coords(N, pairs=True):
    return [(i,) for i in range(1,N+1)] + ([(i,j) for j in range(2,N+1) for i in range(1,j)] if pairs else [])

@lru_cache(None)
def allowed(K,M,n):
    m = np.arange(1<<n,dtype=np.int64)
    b = lambda i: (m>>(i-1)) & 1
    r = 2*b(n)
    for i in range(1,n//2+1):
        r += (1 if 2*i==n else 2)*b(i)*b(n-i)
    return m[(r<=K)&((r>0)|(n<M))]

def matrix(K,M,T,C,inc=None):
    rr, cc, vv, rhs, labels, records = [],[],[],[],[],[]
    width = len(C)
    for n in T:
        keys = [c for c in C if c[-1]<=n and (inc is None or (n,c) in inc)]
        masks = allowed(K,M,n)
        vecs = np.empty((len(masks),len(keys)),dtype=np.uint8)
        for j,c in enumerate(keys):
            test = sum(1<<(i-1) for i in c)
            vecs[:,j] = (masks & test)==test
        _,idx = np.unique(np.packbits(vecs,axis=1),axis=0,return_index=True)
        masks,vecs = masks[idx],vecs[idx]
        offset = len(rhs)
        labels += [(n,())]+[(n,c) for c in keys]
        rhs += [1]+[0]*len(keys)
        rr.extend([offset]*len(masks)); cc.extend(range(width,width+len(masks))); vv.extend([1]*len(masks))
        a,b = np.nonzero(vecs)
        rr.extend(b+offset+1); cc.extend(a+width); vv.extend([1]*len(a))
        for j,c in enumerate(keys):
            rr.append(offset+1+j); cc.append(C.index(c)); vv.append(-1)
        records.append((width,n,masks))
        width += len(masks)
    return coo_matrix((vv,(rr,cc)),shape=(len(rhs),width)).tocsc(),np.array(rhs),labels,records

def solve(K,M,T,C,inc=None):
    mat,rhs,labels,records = matrix(K,M,T,C,inc)
    obj = np.zeros(mat.shape[1])
    # Free global moments prevent any signs being hidden in variable bounds.
    bounds = [(None,None)]*len(C) + [(0,None)]*(len(obj)-len(C))
    opt = linprog(obj,A_eq=mat,b_eq=rhs,bounds=bounds,method='highs-ds')
    if opt.success:
        laws = {}
        for off,n,masks in records:
            weights = opt.x[off:off+len(masks)]
            sol = [(int(masks[k]),Fraction(float(weights[k])).limit_denominator(10**8)) for k in np.flatnonzero(weights>1e-10)]
            d = lcm(*(v.denominator for _,v in sol))
            laws[n] = [[m,int(d*v)] for m,v in sol]
        return True,laws
    assert opt.status==2,opt.message
    # Relax normalizations only, with slack >= 0. The zero solution is allowed.
    norms = [j for j,(_,c) in enumerate(labels) if not c]
    aux = hstack((mat,eye(len(rhs),format='csc')[:,norms]),format='csc')
    res = linprog(np.r_[obj,np.ones(len(norms))],A_eq=aux,b_eq=rhs,
                  bounds=bounds+[(0,None)]*len(norms),method='highs-ds')
    assert res.success and res.fun>1e-8
    p = -res.eqlin.marginals
    for scale in (1,2,3,6,12,24,120,1000,10**5,10**8):
        q = {n:{} for n in T}
        for c in C:
            places=[(j,n) for j,(n,k) in enumerate(labels) if k==c and abs(p[j])>1e-9]
            if not places: continue
            for j,n in places[:-1]:
                v=round(scale*p[j])
                if v: q[n][c]=v
            v=-sum(row.get(c,0) for row in q.values())
            if v: q[places[-1][1]][c]=v
        for n in T:
            v = np.zeros(len(allowed(K,M,n)),dtype=np.int64)
            for c,w in q[n].items():
                test=sum(1<<(i-1) for i in c)
                v += w*((allowed(K,M,n)&test)==test)
            b=-int(v.min())
            if b: q[n][()]=b
        if sum(row.get((),0) for row in q.values()) < 0:
            return False,{n:[[list(c),int(v)] for c,v in row.items()] for n,row in q.items() if row}
    raise ValueError('rounding margin too small')

def main(K,M,N):
    T=list(range(1,N+1))
    C=coords(N)
    plain,w=solve(K,M,T,coords(N,False)); assert plain
    write(f'plain_{K}_{M}.json',w)
    feasible,q=solve(K,M,T,C); assert not feasible
    T=list(q)
    C=sorted({tuple(c) for row in q.values() for c,v in row if c})
    # Preserving the active support between passes makes the deletion tests small.
    for kind in ('target','moment'):
        for key in tuple(T if kind=='target' else C):
            if key not in (T if kind=='target' else C): continue
            t=[n for n in T if kind!='target' or n!=key]
            cs=[c for c in C if kind!='moment' or c!=key]
            feasible,w=solve(K,M,t,cs)
            if not feasible:
                q=w; T=list(q); C=sorted({tuple(c) for row in q.values() for c,v in row if c})
    evidence=[]
    for n in T:
        ok,w=solve(K,M,[k for k in T if k!=n],C); assert ok
        evidence.append(dict(target=n,laws=w))
    for c in C:
        ok,w=solve(K,M,T,[v for v in C if v!=c]); assert ok
        evidence.append(dict(moment=c,laws=w))
    write(f'core_{K}_{M}.json',dict(K=K,M=M,N=N,targets=T,moments=C,dual=q,deletions=evidence))
    print(K,M,N,T,C,q,flush=True)

if __name__=='__main__': main(*map(int,sys.argv[1:]))
