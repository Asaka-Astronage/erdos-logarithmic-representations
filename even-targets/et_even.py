# 主任 12/03 06:5x 遊び（ET 再開案 E2）: A ⊆ [0,N]、標的集合 T（全部 or 偶数）の各 n ≤ N を A+A が覆う。
# r(n)=順序対の数（a≠b は2回、a=b は1回）。min max_{n∈T} r(n) を MILP で。
import sys, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
def solve(N, even):
    T=[n for n in range(N+1) if (n%2==0 or not even)]
    pairs=[(a,b) for a in range(N+1) for b in range(a,N+1) if a+b<=N]
    nx=N+1; idx={p:nx+i for i,p in enumerate(pairs)}; R=nx+len(pairs); nv=R+1
    rows=[];lo=[];hi=[]
    def add(c,l,h): rows.append(c);lo.append(l);hi.append(h)
    for (a,b),v in idx.items():
        add({v:1,a:-1},-np.inf,0); add({v:1,b:-1},-np.inf,0)
        if a!=b: add({v:1,a:-1,b:-1},-1,np.inf)
        else: add({v:1,a:-1},0,0)
    for n in T:
        ps=[(a,n-a) for a in range(0,n//2+1)]
        add({idx[p]:1 for p in ps},1,np.inf)
        c={idx[p]:(1 if p[0]==p[1] else 2) for p in ps}; c[R]=-1; add(c,-np.inf,0)
    A=lil_matrix((len(rows),nv))
    for r,c in enumerate(rows):
        for k,v in c.items(): A[r,k]=v
    cv=np.zeros(nv); cv[R]=1; ub=np.ones(nv); ub[R]=4*N
    res=milp(c=cv,constraints=LinearConstraint(A.tocsr(),lo,hi),integrality=np.ones(nv),bounds=Bounds(np.zeros(nv),ub),options={"time_limit":120})
    return res.status, (round(res.fun) if res.x is not None else None), ([a for a in range(N+1) if res.x[a]>.5] if res.x is not None else None)
for N in [int(x) for x in sys.argv[1].split(",")]:
    for even in (True,):
        st,v,Aset=solve(N,even)
        print(f"N={N} {'偶数標的' if even else '全標的 '} status={st} min max r={v} |A|={len(Aset) if Aset else None}",flush=True)
