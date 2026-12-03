"""Convert exploratory floats to candidates; independent check.py uses only rationals."""
import argparse
import gzip
import json
import math
from pathlib import Path
import numpy as np
from scipy.linalg import null_space, eigvalsh
from scipy.optimize import minimize_scalar

D=10**15

def pack(a):
    return [int(a[i,j]) for i in range(len(a)) for j in range(i,len(a))]

def export(d,path,target):
    pairs=[[(i,k-i) for i in range(k//2+1)] for k in range(d+1)]
    gaps=[[(i+g,i) for i in range((d-g)//2+1)] for g in range(d+1)]
    c=np.ones(d+1)
    b=np.ones(d+1)
    for i in range(1,d+1):
        c[i]=c[i-1]*(1-.5/i)
    scale=np.rint(128/np.sqrt(c))/128
    addr=pairs+gaps
    n=sum(len(x)**2 for x in addr)+1
    A,Y=np.fromfile(path, dtype=float).reshape(2,n)
    def blocks(data):
        pos=0
        for block in addr:
            m=len(block)
            v=data[pos:pos+m*m].reshape(m,m);pos+=m*m
            yield (v+v.T)/2
    raw=[];H=[];transfer=[np.zeros((len(p),len(p))) for p in pairs]
    for t,(a,y,p) in enumerate(zip(blocks(A),blocks(Y),addr)):
        ss=np.array([scale[i]*scale[j] for i,j in p])
        sc=np.outer(ss,ss)
        if t<=d:
            raw.append(np.rint(a/sc*D).astype(np.int64))
        else:
            hy=np.rint(y*sc*D).astype(np.int64)
            shift=max(100,math.ceil(-eigvalsh(hy/D)[0]*D)+100)
            hy+=np.eye(len(hy),dtype=np.int64)*shift
            H.append(pack(hy))
            for i,(s,u) in enumerate(p):
                for j,(v,w) in enumerate(p):
                    k=s+w
                    l,r=min(s,w),min(u,v)
                    transfer[k][l,r]+=hy[i,j]/D
    # For each mu the Schur complement gives the least rank-one multiplier.
    # Whiten the trace matrix, then diagonalize on h-perp once per block.
    q=[]
    for k,p in enumerate(pairs):
        t=(transfer[k]+transfer[k].T)/2
        h=np.array([1. if i==j else 2. for i,j in p])
        root=np.sqrt(h*(31/32)**k)
        m=t/np.outer(root,root)
        hh=h/root
        length=np.linalg.norm(hh)
        e=hh/length
        U=null_space(e[None,:])
        w,v=np.linalg.eigh(U.T@m@U)
        q.append((length**2,e@m@e,w,(v.T@U.T@m@e)**2))
    left=max([0.]+[v[2][-1] for v in q if len(v[2])])+1e-11
    def lambdas(mu):
        return np.array([(x-mu+np.sum(a/(mu-w)))/h2 for h2,x,w,a in q])
    def cost(mu):
        return b@lambdas(mu)+32*mu
    opt=minimize_scalar(cost,method="bounded",bounds=(left,left+.01),options={"xatol":1e-14})
    mu_int=math.ceil(max(opt.x,left)*D)+10
    lam=[math.ceil(z*D)+100 for z in lambdas(mu_int/D)]
    # The raw primal is independently repaired by one Wick mixture. Store
    # integer coefficients before the exact square-equality correction.
    cert=dict(degree=d,den=D,alpha="1/2",C=int(round(A[0]*D)),
              raw=[pack(x) for x in raw],H=H,mu=mu_int,lam=lam)
    # Bound small normalized PSD violations and use a strictly positive margin.
    # Gaps introduced by rounding/equality repair are checked separately.
    mingram=min(eigvalsh(x)[0] for x in blocks(A))
    eps=max(1e-9, -mingram*1.1+1e-9,-A[-1]*2+1e-9)
    cert['mix']=min(D,math.ceil(eps*D))
    # deterministic compressed encoding
    Path(target).write_bytes(gzip.compress(json.dumps(cert,separators=(',',':')).encode(),mtime=0))
    print(target,'unverified primal',A[0],'mix',eps,'dual approximate',cost(mu_int/D))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('degree',type=int);p.add_argument('input');p.add_argument('output')
    a=p.parse_args()
    export(a.degree,a.input,a.output)
