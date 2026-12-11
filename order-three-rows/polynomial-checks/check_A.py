import numpy as np, itertools
def chi(x,p):
    x%=p; return 0 if x==0 else (1 if pow(x,(p-1)//2,p)==1 else -1)
def nonsq(p): return next(n for n in range(2,p) if chi(n,p)==-1)
def run(curves,p,dim):
    shp=(p,)*dim; F=[]
    for C in curves:
        A=np.zeros(shp)
        for x in set(C): A[x]=1
        F.append(np.fft.fftn(A))
    pred=1.0; cov=np.zeros(shp,bool); tot=np.zeros(shp)
    k=3 if dim==3 else 2
    for T in itertools.combinations_with_replacement(range(len(curves)),k):
        prod=np.ones(shp,complex)
        for i in T: prod=prod*F[i]
        R=np.rint(np.fft.ifftn(prod).real)
        c=R>0; pred*=1-c.mean(); cov|=c
    U=np.zeros(shp)
    for x in set(q for C in curves for q in C): U[x]=1
    Rall=np.rint(np.fft.ifftn(np.fft.fftn(U)**k).real)
    return 1-cov.mean(), pred, int(Rall.max()), (Rall==0).mean()
# 較正：二項 P1（p=101）と三項の重み 1,2,3（p=101）
p=101; i3=pow(3,-1,p)
P1=[[(x,a*x*x%p) for x in range(p)] for a in (1,2,4*i3%p)]
m,pr,mx,_=run(P1,p,2); print(f"calib P1 p=101 miss={m:.5f} pred={pr:.5f} maxR2={mx}")
W=[[(w*t%p,w*t*t%p,w*t**3%p) for t in range(p)] for w in (1,2,3)]
m,pr,mx,_=run(W,p,3); print(f"calib weights123 p=101 miss={m:.5f} pred={pr:.5f} ratio={m/pr:.3f} maxR3={mx}")
# (v-a)：C~_k = (t,t^2,t^3+k t)+(0,k/3,0)、k=0,1,ν
for p in [61,101,131]:
    i3=pow(3,-1,p); nu=nonsq(p)
    curves=[[(t%p,(t*t+k*i3)%p,(t**3+k*t)%p) for t in range(p)] for k in (0,1,nu)]
    m,pr,mx,m2=run(curves,p,3)
    print(f"(v-a) p={p} (p mod 3={p%3}) miss={m:.5f} pred={pr:.5f} ratio={m/pr:.3f} maxR3={mx} check_union_miss={m2:.5f}")
# 補題C (c)：2C_k+h_k = {P(x,D): D-k/3 が平方(0 含む)}、P(x,D)=(2x,2x^2+2D,2x^3+6xD)
for p in [13,23,31]:
    i3=pow(3,-1,p); ok=True
    for k in range(p):
        S={((a+b)%p,(a*a+b*b+2*k*i3)%p,(a**3+k*a+b**3+k*b)%p) for a in range(p) for b in range(p)}
        T={(2*x%p,(2*x*x+2*D)%p,(2*x**3+6*x*D)%p) for x in range(p) for D in range(p) if chi(D-k*i3,p)>=0}
        ok&=(S==T)
    print(f"lemmaC(c) p={p}: all k equal {ok}")
