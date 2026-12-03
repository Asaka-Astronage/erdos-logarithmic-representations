"""Separate lifts of a single arc-supported terminal law using local cubic rows."""
import json
import sys
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


def find(M,N):
    events = {F(0),F(1)}
    for i in range(1,N+1):
        for k in range(i):
            events.update((F(5*k+2,5*i),F(5*k+3,5*i)))
    edges=sorted(events)
    templates=set()
    for a,b in zip(edges,edges[1:]):
        x=(a+b)/2
        templates.add(sum(1<<i for i in range(1,N+1) if F(2,5)<x*i%1<F(3,5)))
    masks=set()
    for v in sorted(templates, key=int.bit_count,reverse=True):
        if v in masks:
            continue
        x=v
        while x:
            masks.add(x)
            x=(x-1)&v
    masks.add(0)
    masks=np.array(sorted(x|1 for x in masks))
    bits=[(masks>>i)&1 for i in range(N+1)]
    rows,names=[],[]
    for s in range(1,N+1):
        T=sum(bits[i]*bits[s-i] for i in range((s+1)//2))
        H=bits[s//2] if not s%2 else 0
        for j in range(s+1):
            for flag in ([0,1] if s>=M else [0]):
                v=(1-T if not flag else T+H-1)*bits[j]
                if np.any(v):
                    names.append((s,j,flag))
                    rows.append(v)
    # Nonnegative local functions; find a sum negative throughout the terminal support.
    A=np.array(rows,dtype=np.int8)
    mat=csr_matrix(np.column_stack([A.T,np.ones(len(masks),dtype=np.int8)]))
    res=linprog(np.r_[np.ones(len(names)),-10000.],A_ub=mat,b_ub=np.zeros(len(masks)),
                bounds=[(0,None)]*len(names)+[(0,1)],method='highs-ds')
    assert res.success
    print(M,N,len(masks),res.x[-1],flush=True)
    if res.x[-1]<1e-8:
        return False
    for a in (1,2,6,24,120,1000,100000):
        v=np.rint(res.x[:-1]*a).astype(int)
        high=int((v@A).max())
        if high < 0:
            data=dict(M=M,N=N,maximum=high,terms=[[*name,int(w)] for name,w in zip(names,v) if w])
            Path('phase_cut.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
            print(data,flush=True)
            return True
    raise ArithmeticError('no integer cut')

if __name__=='__main__':
    for n in range(int(sys.argv[2]),int(sys.argv[3])+1):
        if find(int(sys.argv[1]),n):
            break
