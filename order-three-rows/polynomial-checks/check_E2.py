import numpy as np, random
def chi(x,p):
    x%=p; return 0 if x==0 else (1 if pow(x,(p-1)//2,p)==1 else -1)
random.seed(91209)
def curve(p):
    while True:
        M=[[random.randrange(p) for _ in range(3)] for _ in range(3)]  # rows: coord, cols: t,t^2,t^3
        d=(M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))%p
        if d: return [tuple(sum(M[i][j]*pow(t,j+1,p) for j in range(3))%p for i in range(3)) for t in range(p)]
for p in [29,31,41,47]:
    best=0; ens=[]
    for _ in range(120):
        F=[]
        for _ in range(3):
            A=np.zeros((p,p,p))
            for x in curve(p): A[x]+=1
            F.append(np.fft.fftn(A))
        R=np.rint(np.fft.ifftn(F[0]*F[1]*F[2]).real)
        best=max(best,(R>0).mean()); ens.append((R**2).sum()/p**3)
    print(f"p={p} mod3={p%3} colored-cover max={best:.3f} energy min={min(ens):.3f}",flush=True)
def D5(x,a,p): return (x**5-5*a*x**3+5*a*a*x)%p
for p in [13,17,23,11,31]:
    a=1
    S={(D5(u,a,p),(u+D5(v,a,p))%p,(u*u+v+D5(w,a,p))%p) for u in range(p) for v in range(p) for w in range(p)}
    crit=[x for x in range(p) if (5*x**4-15*a*x*x+5*a*a)%p==0]
    print(f"Dickson p={p} mod5={p%5} bijective={len(S)==p**3} F_p-critical points={len(crit)}")
