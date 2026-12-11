import itertools
def chi(x,p):
    x%=p; return 0 if x==0 else (1 if pow(x,(p-1)//2,p)==1 else -1)
for p in [23,29]:
    i2=pow(2,-1,p); i3=pow(3,-1,p)
    k1,k2,k3=1,4,9; a=(1,1,-1)
    C=[[(t%p,(ai*t*t)%p,(t**3+ki*t)%p) for t in range(p)] for ai,ki in zip(a,(k1,k2,k3))]
    def fib(T):
        R={}
        for P in itertools.product(*[C[i] for i in T]):
            v=tuple(sum(c[j] for c in P)%p for j in range(3)); R[v]=R.get(v,0)+1
        return R
    R=fib((0,1,2))
    k=(k1+k2)*i2%p; m=(k1-k2)*i2%p; c0=(k-k3)%p
    agree=tot=0
    for X in range(p):
        for Y in range(p):
            for Z in range(p):
                q=(Y-X*X)%p; A=(3*i2*q+c0)%p; B=(Z-X**3-k3*X)%p
                if (A*A-m*m)%p==0: continue
                D=((B-2*A*X)**2+2*q*(A*A-m*m))%p
                tot+=1; agree+= ((R.get((X,Y,Z),0)>0)==(chi(D,p)>=0))
    print(f"p={p} colored max fiber={max(R.values())} cover={len(R)/p**3:.4f} agree(chi(Delta)>=0)={agree}/{tot}")
    Rm=fib((0,0,2)); print(f"p={p} mixed (C1,C1,C3) max fiber={max(Rm.values())} (p-1={p-1})")
for p in [11,17,23,29,13]:
    S={((a**3)%p,(a+b**3)%p,(a*a+b+c**3)%p) for a in range(p) for b in range(p) for c in range(p)}
    print(f"triangular p={p} (mod3={p%3}) bijective={len(S)==p**3}")
