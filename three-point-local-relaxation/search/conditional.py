"""Condition a putative cubic solution on one literal and project to pairs."""
import json
import sys
from itertools import combinations
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix, vstack, hstack, block_diag
from projected_search import subsets

def getrows(m,n,j,b,fixed):
    data=[]
    for s in range(j,n+1):
        a=subsets(s)
        a=a[(a>>(j-1)&1)==b]
        for i,val in fixed:
            if i<=s: a=a[((a>>(i-1))&1)==val]
        t=(a>>(s-1))&1
        for i in range(1,(s+1)//2): t+=((a>>(i-1)) & (a>>(s-i-1)) & 1)
        h=0 if s%2 else (a>>(s//2-1))&1
        a=a[(t<=1)&(t+h>=int(s>=m))]
        data.append((s,a))
    return data

def propagate(data,degree):
    maximum=data[-1][0]
    patterns=[(sum(1<<(i-1) for i in S),S) for d in range(1,degree+1) for S in combinations(range(1,maximum+1),d)]
    seen=set()
    steps=[]
    while True:
        old=len(seen)
        for k,(s,a) in enumerate(data):
            if len(a)==0: return steps,s
            for mask,S in patterns:
                if S[-1]>s:continue
                u=a&mask
                for state in range(1<<len(S)):
                    v=sum(1<<(i-1) for h,i in enumerate(S) if state>>h&1)
                    if (mask,v) in seen or (u==v).any(): continue
                    seen.add((mask,v)); steps.append((s,mask,v))
                    for t,(ss,aa) in enumerate(data):
                        if ss>=S[-1] and t!=k: data[t]=(ss,aa[(aa&mask)!=v])
        if len(seen)==old: return steps,0

def conflict(m,n,j,b,*literals):
    fixed=[(abs(h),int(h>0)) for h in literals]
    data=getrows(m,n,j,b,fixed)
    tag="_".join(map(str,(m,n,j,b,*literals)))
    steps,empty=propagate(data,2)
    if empty:
        Path(f'branch_{tag}.json').write_text(json.dumps(dict(m=m,n=n,j=j,b=b,fixed=fixed,steps=steps,empty=empty),separators=(',',':'))+'\n')
        print('empty',m,n,j,b,empty,flush=True)
        return
    # Each polynomial is specified by a coefficient on each shared feature.
    # Put the opposing coefficient in the last row. Price via local truth tables.
    km=[]; tm=[]
    for s,aa in data:
        masks=[0]+[sum(1<<(i-1) for i in S) for d in (1,2) for S in combinations(range(1,s+1),d)
            if j not in S and S[-1]<n]
        # Drop globally fixed features or duplicate columns of features as seen in this scope.
        if s!=n: masks=[0]+[c for c in masks[1:] if np.any((aa&c)==c) and np.any((aa&c)!=c)]
        km.append(masks)
        tm.append(csr_matrix(np.array([np.ones(len(aa),np.int8) if not c else (aa&c)==c for c in masks],np.int8).T))
    ids={c:i for i,c in enumerate(km[-1])}
    proj=[]
    for masks in km[:-1]: proj.append([ids[c] for c in masks])
    lens=[len(k) for k in km[:-1]]
    count=sum(lens)
    rng=np.random.default_rng(818)
    pools=[np.unique(rng.integers(0,len(a),min(16,len(a)))) for s,a in data]
    print('branch',m,n,j,b,'scope sizes', [len(a) for s,a in data], 'vars',count,flush=True)
    # Maximize the minimum of a zero-sum family of local polynomials.
    # Instead fix sum of constants = -1, minimize coefficient l1 norm.
    gather=coo_matrix((np.ones(count),(np.concatenate(proj),np.arange(count))),shape=(len(ids),count)).tocsr()
    for it in range(60):
        left=block_diag([mat[ix] for mat,ix in zip(tm[:-1],pools[:-1])],format='csr')
        right=-tm[-1][pools[-1]]@gather
        mat=vstack((left,right),format='csr')
        target=np.r_[np.zeros(left.shape[0]),-np.ones(right.shape[0])]
        # q_i=-row_i, q_N=+sum_i-1; q_i>=0.
        z=linprog(np.ones(2*count),A_ub=hstack((mat,-mat),format='csc'),b_ub=target,
                  method='highs',options={'time_limit':35})
        if not z.success:
            print('solver',it,z.message,flush=True);return
        co=z.x[:count]-z.x[count:]
        cut=[];off=0; tot=0; need=False
        for k,(s,aa) in enumerate(data):
            if k==len(data)-1: v=np.rint(gather@np.rint(co*100000)).astype(np.int64)
            else:
                sz=lens[k];v=-np.rint(co[off:off+sz]*100000).astype(np.int64);off+=sz
            v[0]=0
            score=tm[k]@v
            low=int(score.min())
            q={c:int(w) for c,w in zip(km[k],v) if w};q[0]=-low
            cut.append([s,q]);tot-=low
            bad=np.flatnonzero(score<min(score[pools[k]])-1)
            if len(bad):
                ix=rng.choice(bad,min(60,len(bad)),replace=False)
                pools[k]=np.unique(np.r_[pools[k],ix,np.argmin(score)]);need=True
        print('price',it,sum(map(len,pools)),tot,flush=True)
        if tot<0:
            Path(f'branch_{tag}.json').write_text(json.dumps(dict(m=m,n=n,j=j,b=b,fixed=fixed,steps=steps,dual=cut),separators=(',',':'))+'\n')
            return
        if not need:return
if __name__=='__main__': conflict(*map(int,sys.argv[1:]))
