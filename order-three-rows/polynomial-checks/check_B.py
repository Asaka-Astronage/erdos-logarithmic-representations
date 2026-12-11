import random, itertools
def chi(x,p):
    x%=p
    return 0 if x==0 else (1 if pow(x,(p-1)//2,p)==1 else -1)
def det(M,p):
    M=[r[:] for r in M]; n=len(M); D=1
    for c in range(n):
        piv=next((r for r in range(c,n) if M[r][c]%p),None)
        if piv is None: return 0
        if piv!=c: M[c],M[piv]=M[piv],M[c]; D=-D
        D=D*M[c][c]%p; inv=pow(M[c][c],-1,p)
        for r in range(c+1,n):
            f=M[r][c]*inv%p
            if f:
                for k in range(c,n): M[r][k]=(M[r][k]-f*M[c][k])%p
    return D%p
def sylv(f,g,p):  # f,g: high-degree-first coefficient lists
    m,n=len(f)-1,len(g)-1; N=m+n; M=[]
    for i in range(n): M.append([0]*i+f+[0]*(N-m-i-1+1))
    for i in range(m): M.append([0]*i+g+[0]*(N-n-i-1+1))
    return [r[:N] for r in M]
def strip(f):
    while len(f)>1 and f[0]==0: f=f[1:]
    return f
def interp(xs,ys,p):  # returns low-first coeffs
    n=len(xs); coef=[0]*n
    for i in range(n):
        num=[1]; den=1
        for j in range(n):
            if j==i: continue
            num=[( (num[k-1] if k>0 else 0) - xs[j]*(num[k] if k<len(num) else 0))%p for k in range(len(num)+1)]
            den=den*(xs[i]-xs[j])%p
        f=ys[i]*pow(den,-1,p)%p
        for k in range(len(num)): coef[k]=(coef[k]+f*num[k])%p
    return coef
def disc_chi(hi,p):  # hi: high-first; chi of discriminant, 0 if not squarefree/degenerate
    hi=strip([c%p for c in hi]); n=len(hi)-1
    if n<1 or hi[0]==0: return 0
    d=[(c*(n-i))%p for i,c in enumerate(hi[:-1])]
    R=det(sylv(hi,d,p),p)
    D=(-1)**(n*(n-1)//2)*R*pow(hi[0],-1,p)
    return chi(D,p)
def six_sheet(v,w,p):
    a,b,c=w; v1,v2,v3=v; ic=pow(c,-1,p)
    # t3=(v1-a t1-b t2)/c ; F2: a t1^2+b t2^2+c t3^2-v2 ; F3: a t1^3+b t2^3+c t3^3-v3 (polys in t2, coeffs depend on t1)
    def polys(t1):
        A=(v1-a*t1)*ic%p; B=(-b*ic)%p   # t3 = A + B t2
        F2=[(b+c*B*B)%p,(2*c*A*B)%p,(a*t1*t1+c*A*A-v2)%p]
        F3=[(b+c*B**3)%p,(3*c*A*B*B)%p,(3*c*A*A*B)%p,(a*t1**3+c*A**3-v3)%p]
        return F2,F3
    xs=list(range(1,14)); ys=[det(sylv(*polys(x),p),p) for x in xs]
    lo=interp(xs,ys,p)
    while len(lo)>1 and lo[-1]==0: lo.pop()
    return lo[::-1]
def three_sheet(v,w,p):  # weights (a,a,b)
    a,_,b=w; v1,v2,v3=v
    # g(t)=2a^2(v3-b t^3)-3a(v1-b t)(v2-b t^2)+(v1-b t)^3, high-first in t
    c3=(-2*a*a*b - 3*a*b*b - b**3)%p
    c2=(3*a*b*v1 + 3*b*b*v1)%p
    c1=(3*a*b*v2 - 3*b*v1*v1)%p
    c0=(2*a*a*v3 - 3*a*v1*v2 + v1**3)%p
    return [c3,c2,c1,c0]
def cubic111(v,p):
    v1,v2,v3=v; i2=pow(2,-1,p); i6=pow(6,-1,p)
    e1=v1; e2=(v1*v1-v2)*i2%p; e3=(v1**3-3*v1*v2+2*v3)*i6%p
    return [1,(-e1)%p,e2,(-e3)%p]
random.seed(1209)
for p,a in [(31,5),(37,5),(41,5)]:
    W=[1,a%p,(2-a)%p,(3-2*a)%p,(2*a-1)%p]
    zs=[x for k in (2,3) for x in itertools.combinations_with_replacement(W,k) if sum(x)%p==0]
    prods=set(); n=0; deg6=set()
    for _ in range(600):
        v=tuple(random.randrange(p) for _ in range(3))
        R6=six_sheet(v,(a,2-a,1),p); deg6.add(len(R6)-1)
        s=[disc_chi(cubic111(v,p),p),disc_chi(three_sheet(v,(a,a,3-2*a),p),p),disc_chi(three_sheet(v,(2-a,2-a,2*a-1),p),p),disc_chi(R6,p)]
        if 0 in s: continue
        n+=1; prods.add(s[0]*s[1]*s[2]*s[3])
    print(f"p={p} a={a} zero-sums={zs} samples={n} deg6={deg6} products={prods}")
# 命題Σ：D=(u,u^2+cu+k,u^3+1.5c u^2+1.5K u+e), D'=(v,v^2-cv+k',v^3-1.5c v^2+1.5K v-e)
for p in [13,29,31]:
    i2=pow(2,-1,p); ok=True
    for (c,k,kk,e) in [(1,2,3,4),(0,1,5,0),(3,0,7,2)]:
        K=k+kk; m=(c*c-2*K)%p; cnt={}
        for u in range(p):
            for w in range(p):
                x=(u+w)%p; y=(u*u+c*u+k+w*w-c*w+kk)%p
                z=(u**3+3*c*i2*u*u+3*K*i2*u+e + w**3-3*c*i2*w*w+3*K*i2*w-e)%p
                assert (2*z-(3*x*y-x**3))%p==0
                cnt[(x,y,z)]=cnt.get((x,y,z),0)+1
        pred={(x,y,(3*x*y-x**3)*i2%p) for x in range(p) for y in range(p) if chi(2*y-x*x+m,p)!=-1}
        ok&= set(cnt)==pred and max(cnt.values())<=2
    print(f"Sigma p={p}: inclusion+cover set+mult<=2 all {ok}")
