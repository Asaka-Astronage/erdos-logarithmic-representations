import numpy as np, itertools
def chi(x,p):
    x%=p; return 0 if x==0 else (1 if pow(x,(p-1)//2,p)==1 else -1)
a=(1,-6,15); c=(4,9,36); d=(25,0,-9); e=(0,1,3)
for p in [31,37,41,43,47,53]:
    F=[]
    for i in range(3):
        A=np.zeros((p,p,p))
        for t in range(p): A[t%p,(a[i]*t*t)%p,(c[i]*t**3+d[i]*t*t+e[i]*t)%p]+=1
        F.append(np.fft.fftn(A))
    col=np.rint(np.fft.ifftn(F[0]*F[1]*F[2]).real)
    mx={}
    for T in itertools.combinations_with_replacement(range(3),3):
        if len(set(T))==3: continue
        R=np.rint(np.fft.ifftn(F[T[0]]*F[T[1]]*F[T[2]]).real); mx[T]=int(R.max())
    U=F[0]+F[1]+F[2]; RU=np.rint(np.fft.ifftn(U**3).real)
    print(f"p={p} chi(170)={chi(170,p):+d} colored max={int(col.max())} others max={max(mx.values())} union maxR3={int(RU.max())} union miss={(RU==0).mean():.4f}",flush=True)
