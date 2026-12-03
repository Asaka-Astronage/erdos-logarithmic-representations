"""Rational interval proof for the fourth/second moment ratio of Dedekind eta."""
from fractions import Fraction as F
from math import factorial, isqrt

S=10**18
def fl(x): return x.numerator//x.denominator
def ce(x): return -fl(-x)
def up(n,d): return -((-n)//d)
def ml(a,b): return a*b//S
def mu(a,b): return up(a*b,S)
def sqrtlo(a): return isqrt(a*S)
def sqrthi(a): return sqrtlo(a)+1

def atan_bounds(q):
    a=sum(F((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(12))
    return a,a+F(1,25*q**25)
a,A=atan_bounds(5); b,B=atan_bounds(239)
PL=16*a-4*B; PU=16*A-4*b
assert 3<PL<PU<F(22,7)

def exp_table(M,last):
    # The exponent at slot i is -pi*i/(6M). Alternating Taylor remainder
    # at one grid step, followed by outward-rounded interval products.
    lo=PL/(6*M);hi=PU/(6*M)
    l=fl(S*(1-hi+hi**2/2-hi**3/6))
    h=ce(S*(1-lo+lo**2/2))
    L=[S];U=[S]
    for i in range(last):
        L.append(ml(L[-1],l));U.append(mu(U[-1],h))
    return L,U

def cos_bounds(x):
    t=PL*x*2
    # Taylor with an absolute Lagrange remainder and |cos'| <= 1.
    p=sum((-1)**k*t**(2*k)/factorial(2*k) for k in range(15))
    eps=t**30/factorial(30)+2*x*(PU-PL)
    return max(-S,fl((p-eps)*S)),min(S,ce((p+eps)*S))

def power(x,n,mult):
    out=S
    for _ in range(n):out=mult(out,x)
    return out

def bound():
    # I_p = integral over the standard domain y^(p/2)|eta|^(2p) dx dy/y^2.
    # Above y=1 use an exact nonnegative Fourier constant for the lower bound
    # and a coefficient l1-to-l2 bound for the upper one.
    m=256
    L,U=exp_table(2*m,2*m*32)
    assert power(U[2*m],12,mu)*530<S
    assert ((1-F(1,529))**(-2)-1)**2<F(1,50000)
    a1=a2=0
    def g2(j):
        y=F(j,m)
        return ce(mu(U[2*j],U[2*j])/y)
    for j in range(m,32*m):
        y=(2*j+1)*S//(2*m)
        a1+=L[2*j+1]*S//mu(y,sqrthi(y))
        a2+=g2(j)+g2(j+1)
    I1=F(a1,m*S)
    I2=(F(a2,2*m*S)+F(mu(U[-1],U[-1]),S))*(1+F(1,50000))
    # Below y=1 flatten the domain with y=1-v*(1-sqrt(1-x^2)).
    nx,nv,M=2048,256,65536
    L,U=exp_table(M,M)
    assert power(U[866*M//1000],12,mu)*225<S
    tail=1-F(1,225*224)
    tl=fl(S*tail**2);tu=ce(S/tail**4)
    cb=[cos_bounds(F(i,2*nx)) for i in range(nx+1)]
    roots=[]
    for i in range(nx+1):
        t=F(i,2*nx)
        roots.append(isqrt(fl(S*S*(1-t*t))))
    v1=v2=0
    for i in range(nx):
        dl=max(0,S-roots[i]-1);dh=S-roots[i+1]
        clo=cb[i+1][0];chi=cb[i][1]
        for j in range(nv):
            yl=S-up(dh*(j+1),nv); yh=S-dl*j//nv
            el=L[up(yh*M,S)];eu=U[yl*M//S]
            rl=power(el,12,ml);ru=power(eu,12,mu)
            bl=S-2*max(mu(rl,chi),mu(ru,chi))+ml(rl,rl)
            bu=S-2*min(ml(rl,clo),ml(ru,clo))+mu(ru,ru)
            gl=el*S//mu(yh,sqrthi(yh))
            gu=up(mu(eu,eu)*S,yl)
            v1+=ml(dl,ml(gl,ml(bl,tl)))
            v2+=mu(dh,mu(gu,mu(mu(bu,bu),tu)))
    I1+=F(v1,nx*nv*S); I2+=F(v2,nx*nv*S)
    assert I1>0
    upper=PU/3*I2/I1**2
    print("I1 >",fl(I1*10**9),"/ 10^9; I2 <",ce(I2*10**9),"/ 10^9")
    print("eta ratio <",ce(upper*10**9),"/ 10^9")
    assert I1>F(427482679,10**9) and I2<F(219518400,10**9)
    assert upper<F(1257947455,10**9)<F(629,500)
    return upper

if __name__=="__main__":bound()
