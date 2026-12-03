"""Maximize the number of sums in [0,X] subject to a cap at every sum."""
import sys, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
def solve(X,C,tl=60):
    pairs=[(i,j) for i in range(X+1) for j in range(i,X+1)]
    nv=(X+1)+len(pairs)+(X+1)
    ai=lambda i:i; yi={p:X+1+k for k,p in enumerate(pairs)}; ci=lambda n:X+1+len(pairs)+n
    rows=[];lo=[];hi=[]
    M=lil_matrix((len(pairs)*3+(2*X+1)+(X+1)+5,nv)); r=0
    for (i,j) in pairs:
        y=yi[(i,j)]
        if i==j:
            M[r,y]=1;M[r,ai(i)]=-1;lo.append(0);hi.append(0);r+=1
        else:
            M[r,y]=1;M[r,ai(i)]=-1;lo.append(-np.inf);hi.append(0);r+=1
            M[r,y]=1;M[r,ai(j)]=-1;lo.append(-np.inf);hi.append(0);r+=1
            M[r,y]=1;M[r,ai(i)]=-1;M[r,ai(j)]=-1;lo.append(-1);hi.append(np.inf);r+=1
    for n in range(2*X+1):
        for (i,j) in pairs:
            if i+j==n: M[r,yi[(i,j)]]=1 if i==j else 2
        lo.append(-np.inf);hi.append(C);r+=1
    for n in range(X+1):
        M[r,ci(n)]=1
        for (i,j) in pairs:
            if i+j==n: M[r,yi[(i,j)]]=-1
        lo.append(-np.inf);hi.append(0);r+=1
    M=M[:r]
    cost=np.zeros(nv); cost[[ci(n) for n in range(X+1)]]=-1
    res=milp(cost,constraints=LinearConstraint(M.tocsr(),lo,hi),integrality=np.ones(nv),bounds=Bounds(0,1),options={"time_limit":tl})
    A=[i for i in range(X+1) if res.x is not None and res.x[i]>.5]
    return res.status, -res.fun if res.x is not None else None, A
for C in [2,4,6,8]:
    for X in [10,20,30,40]:
        st,v,A=solve(X,C,tl=60)
        print(f"C={C} X={X} status={st} covered={v}/{X+1} A={A}",flush=True)
