"""Reconstruct basic LP solutions on the supplied supports, with integer elimination."""
from fractions import Fraction
from math import lcm
import json
import numpy as np
from scipy.linalg import qr
from pathlib import Path

def basic_solution(A,b):
    size=A.shape[1]
    p=qr(A.T.astype(float),pivoting=True,mode='economic')[2][:size]
    D=np.column_stack([A[p],b[p]]).astype(object)
    last=1
    for j in range(size-1):
        if not D[j,j]:
            i=next(i for i in range(j+1,size) if D[i,j])
            D[[i,j]]=D[[j,i]]
        lead=D[j,j]
        D[j+1:,j+1:]=(D[j+1:,j+1:]*lead-D[j+1:,j,None]*D[j,j+1:])//last
        last=lead
    v=[Fraction(0)]*size
    for j in reversed(range(size)):
        v[j]=(Fraction(D[j,-1])-sum(D[j,i]*v[i] for i in range(j+1,size) if D[j,i]))/D[j,j]
    assert (A@v==b).all()
    return v

def recover(laws, coords, inc=None):
    keys=[(int(n),m) for n,law in laws.items() for m,_ in law]
    rows=[]; rhs=[]
    def row(n,c):
        bits=sum(1<<(j-1) for j in c)
        return np.array([int(k==n and m & bits==bits) for k,m in keys])
    for n in laws:
        rows.append(row(int(n),())); rhs.append(1)
    for c in coords:
        owners=[int(n) for n in laws if max(c)<=int(n) and (inc is None or (int(n),tuple(c)) in inc)]
        if not owners: continue
        r0=row(owners[0],c)
        for n in owners[1:]:
            rows.append(row(n,c)-r0); rhs.append(0)
    A=np.array(rows); b=np.array(rhs)
    v=basic_solution(A,b)
    assert min(v)>=0
    d=lcm(*(t.denominator for t in v))
    result={n:[] for n in laws}
    for (n,m),t in zip(keys,v):
        if t: result[str(n)].append([m,int(t*d)])
    return result

def normalize(laws,coords,inc=None):
    vals={}
    for n,law in laws.items():
        total=sum(v for m,v in law)
        for c in coords:
            if max(c)>int(n) or (inc is not None and (int(n),tuple(c)) not in inc): continue
            f=Fraction(sum(v for m,v in law if all(m>>(i-1)&1 for i in c)),total)
            if vals.setdefault(tuple(c),f)!=f:
                return recover(laws,coords,inc)
    return laws

def repair_files(K,M):
    path=Path(f'core_{K}_{M}.json')
    d=json.loads(path.read_text())
    for w in d['deletions']:
        w['laws']=normalize(w['laws'],[c for c in d['moments'] if c!=w.get('moment')])
    path.write_text(json.dumps(d,separators=(',',':'))+'\n')
    p=Path(f'plain_{K}_{M}.json')
    w=normalize(json.loads(p.read_text()),[(i,) for i in range(1,d['N']+1)])
    p.write_text(json.dumps(w,separators=(',',':'))+'\n')

if __name__=='__main__':
    for K,M in [(2,2),(3,1)]: repair_files(K,M)
