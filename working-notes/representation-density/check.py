"""Exact primal and dual checker. Standard library only. Run with python3 -B."""
import gzip
import json
import math
from fractions import Fraction as F
from pathlib import Path
import re
import sys

def require(x, label):
    if not x: raise ArithmeticError(label)

def unpack(arr,n,D):
    require(len(arr)==n*(n+1)//2,"triangle size")
    a=[[F(0)]*n for _ in range(n)]
    t=0
    for i in range(n):
        for j in range(i,n):
            a[i][j]=a[j][i]=F(arr[t],D)
            t+=1
    return a

def pd(a,label):
    n=len(a)
    require(all(a[i][j]==a[j][i] for i in range(n) for j in range(i)),(label,"symmetry"))
    den=math.lcm(*(v.denominator for row in a for v in row))
    m=[[v.numerator*(den//v.denominator) for v in row] for row in a]
    old=1
    for i in range(n):
        piv=m[i][i]
        require(piv>0,(label,i,"nonpositive pivot"))
        for j in range(i+1,n):
            for k in range(j,n):
                v,r=divmod(piv*m[j][k]-m[i][j]*m[i][k],old)
                require(r==0,"Bareiss division")
                m[j][k]=v
        old=piv

def rising(alpha,d):
    c=[F(1)]
    for k in range(d): c.append(c[-1]*(alpha+k)/(k+1))
    return c

def check(path):
    R=json.loads(gzip.decompress(Path(path).read_bytes()))
    d,D=R['degree'],R['den']
    alpha=F(R['alpha'])
    require(d>=0 and D>0 and alpha==F(1,2),'header')
    c=rising(alpha,d); b=rising(2*alpha,d)
    rho=F(31,32)
    def h(i,j): return 1 if i==j else 2
    pairs=[[(i,k-i) for i in range(k//2+1)] for k in range(d+1)]
    gaps=[[(j+g,j) for j in range((d-g)//2+1)] for g in range(d+1)]
    require(len(R['raw'])==len(R['H'])==len(R['lam'])==d+1,'degree count')
    C=F(R['C'],D); mix=F(R['mix'],D)
    require(0<=mix<=1,'Wick mixture')
    upper=(1-mix)*C+2*mix
    P=[];tr=F(0)
    for k,T in enumerate(pairs):
        a=unpack(R['raw'][k],len(T),D)
        hvec=[h(i,j) for i,j in T]
        def total():return sum(hvec[i]*hvec[j]*x for i,row in enumerate(a) for j,x in enumerate(row))
        a[0][0]+=(b[k]*C-total())/hvec[0]**2
        for i,(s,t) in enumerate(T):
            for j in range(len(T)): a[i][j]*=1-mix
            a[i][i]+=mix*(2 if s==t else 1)*c[s]*c[t]
            tr+=rho**k*h(s,t)*a[i][i]
        require(total()==upper*b[k],"square identity")
        pd(a,('P',k));P.append(a)
    require(tr<=32*upper,"trace P")
    trH=F(0)
    for g,T in enumerate(gaps):
        a=[[P[i+v][min(i,v)][min(j,u)]-(c[i]*c[u] if g==0 else 0) for u,v in T] for i,j in T]
        pd(a,('H',g))
        trH+=sum(h(i,j)*rho**(i+j)*a[v][v] for v,(i,j) in enumerate(T))
    require(trH<=tr<=32*upper,"trace H")
    # Build dual coefficient tensors in raw coordinates. Every ordered matrix
    # entry is added once, then symmetrized to match the trace pairing.
    mu=F(R['mu'],D);lam=[F(t,D) for t in R['lam']]
    require(mu>=0,"trace multiplier")
    S=[[[F(0)]*len(T) for _ in T] for T in pairs]
    center=F(0)
    for g,T in enumerate(gaps):
        Y=unpack(R['H'][g],len(T),D)
        pd(Y,('dual H',g))
        for a,(i,j) in enumerate(T):
            for e,(u,v) in enumerate(T):
                S[i+v][min(i,v)][min(j,u)]+=Y[a][e]
                if g==0: center+=Y[a][e]*c[i]*c[u]
    for k,T in enumerate(pairs):
        raw=S[k]
        y=[[lam[k]*h(*l)*h(*r)-(raw[i][j]+raw[j][i])/2
            for j,r in enumerate(T)] for i,l in enumerate(T)]
        for i,p in enumerate(T): y[i][i]+=mu*rho**k*h(*p)
        pd(y,('dual P',k))
    denom=sum(x*y for x,y in zip(b,lam))+32*mu
    require(denom>0,"dual denominator")
    lower=center/denom
    require(lower<upper,"bracket")
    unit=10**9
    print(f"PASS d={d} alpha={alpha}: {lower*unit//1}/{unit} < C* <= {-((-upper*unit)//1)}/{unit}; {4*(d+1)} positive-definite rational matrices")
    return lower,upper

if __name__=="__main__":
    paths=sys.argv[1:]
    if paths[:1]!=["--reports"]:
        for path in paths: check(path)
    else:
        tables=[]
        for name in ("REPORT.md","FULL_REPORT.md"):
            rows=re.findall(r"^\| (\d+) \| (\d+\.\d+) \| (\d+\.\d+) \|$",Path(name).read_text(),re.M)
            tables.append({int(d):(F(lo),F(hi)) for d,lo,hi in rows})
        require(tables[0]==tables[1] and tables[0],"published tables")
        remaining=tables[0].copy()
        for path in paths[1:]:
            degree=json.loads(gzip.decompress(Path(path).read_bytes()))["degree"]
            lo,hi=check(path)
            printed_lo,printed_hi=remaining.pop(degree)
            require(printed_lo<lo<hi<=printed_hi,("published bounds",degree))
        require(not remaining,"missing published degrees")
        print("PASS both reports give the verified outward rational endpoints.")
