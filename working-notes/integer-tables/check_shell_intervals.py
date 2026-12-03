"""Outward decimal enclosures of the eight-shell bounds, including joint hole moments."""
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec=62
def lo(x):return x.next_minus()
def hi(x):return x.next_plus()

class I:
    def __init__(self,a,b=None):
        self.a=Decimal(str(a));self.b=self.a if b is None else Decimal(str(b))
    @staticmethod
    def of(v):return v if isinstance(v,I) else I(v)
    def __add__(self,v):
        v=self.of(v);return I(lo(self.a+v.a),hi(self.b+v.b))
    __radd__=__add__
    def __neg__(self):return I(self.b.copy_negate(),self.a.copy_negate())
    def __sub__(self,v):return self+-self.of(v)
    def __rsub__(self,v):return self.of(v)+-self
    def __mul__(self,v):
        v=self.of(v);z=[a*b for a in (self.a,self.b) for b in (v.a,v.b)]
        return I(lo(min(z)),hi(max(z)))
    __rmul__=__mul__
    def __truediv__(self,v):
        v=self.of(v);assert v.a>0 or v.b<0
        return self*I(lo(1/v.b),hi(1/v.a))
    def __rtruediv__(self,v):return self.of(v)/self
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        acc=I(1);p=self
        while n:
            if n%2: acc=acc*p
            n//=2
            if n:p=p*p
        return acc
    def sqrt(self):return I(lo(self.a.sqrt()),hi(self.b.sqrt()))
    def exp(self):return I(lo(self.a.exp()),hi(self.b.exp()))
    def log(self):return I(lo(self.a.ln()),hi(self.b.ln()))

def atan_inv(n):
    terms=[Fraction((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(56)]
    left=sum(terms);right=left+Fraction(1,113*n**113)
    return I((I(left.numerator)/left.denominator).a,(I(right.numerator)/right.denominator).b)
pi=16*atan_inv(5)-4*atan_inv(239)
def asin(v):
    y=I(0)
    coef=Fraction(1)
    for n in range(40):
        y+=I(coef.numerator)/coef.denominator*v**(2*n+1)
        coef*=Fraction((2*n+1)**2,2*(n+1)*(2*n+3))
    tail=v**81/(1-v*v)
    return I(y.a,(y+tail).b)

def show(name,x,limit):
    assert x.b<Decimal(str(limit)),(name,x.b,limit)
    print(name,'upper',f'{x.b:.10g}','certified <',limit)

def rate(k,u):
    k,u=I.of(k),I.of(u)
    return k*(k/u).log()-k+u
def coeff(u):return (2*I.of(u)/pi).sqrt()
def bd(n,u,cut):
    lim=max((I(n).sqrt()+1).b,(I(cut)+1).b)
    return 2*I(u)/pi*(pi/2-2*asin((I(lim)/n).sqrt())-I(3)/n)
def cap(k,u):
    v=I('1e-12')
    return (k*v/(1-v)).exp()/((2*pi*k).sqrt()*(1-I.of(u)/((1-v)*(k+1))))

mu=I('82.25');late_u=I('65.5');P=211;M=2**P
xi=I('.00814')
z=I('.00046');z6=I('1e-8')
hcap=I('1e-12')
thresholds=(96,107,123,143,168,199,235,279)
for j,threshold in enumerate(thresholds,1):
    value=76*(1+2**j*I(2).log()).sqrt().sqrt()
    assert threshold-2 < value.a <= value.b < threshold-1
print('eight shell thresholds',*thresholds)
log_y=512*I(2).log()
log_density_risk=2*log_y-2**32*rate(15,2*coeff(mu))
log_low_core_risk=log_y-I('1e-6')*I(M).sqrt()/(16*84)
assert log_density_risk.b < I('.001').log().a
assert log_low_core_risk.b < I('.001').log().a
print('density and low-core concentration failure each certified < .001')
prob_single=coeff(mu)/I(2**127).sqrt()
show('max individual trial at late sums',prob_single,'1e-12')
parts=[(8,105,I(60),I(60)),(16,121,I(60),I(60)),(32,141,I(60),I(60)),(64,166,I(60),I(60)),
       (128,179,I(68),I(68)),(212,221,mu,mu),(256,225,(late_u*mu).sqrt(),mu),(512,276,I('65.501'),mu)]
loss=I(0)
for bit,k,u,peak in parts:
    f=cap(k-1,u) if bit>=212 else I(1)
    loss+=(1+4*coeff(peak)*I(2**bit).sqrt())*f*(-rate(k-1,u)).exp()
loss+=2*(2**16+100)*(-rate(74,'8.3')).exp()
show('forcing loss',loss,xi.a)
tail=late_u+2*(coeff(mu)*coeff(late_u)-coeff(late_u)**2)*asin((I(M)/2**256).sqrt())
show('late unconditional mean',tail,'65.501')

for n,claim in [(1600,'47.64'),(2**16,'55.21'),(2**32,'59.70')]:
    assert bd(n,60,0).a>Decimal(claim)
initial=sum(n*(-(1-xi)*b).exp() for n,b in [(1523,12),(2**16,I('47.64')),(2**32,I('55.21')),(2**66,I('59.70'))])
show('initial holes',initial,'.011')
def hole_moment(bit,s,threshold):
    adjusted=xi+I(2*(s-1)*8)/2**28
    zmean=I(0)
    for start,end,m,c in [(66,88,60,2**56),(88,150,68,2**64),(150,P,'82.25',2**128)]:
        if bit>start:
            zmean+=2*I(2**min(bit,end)).sqrt()*(-(1-adjusted)*bd(2**start,m,c)).exp()
    return (zmean/(threshold-I(s-1)/2**33))**s
short=hole_moment(130,4,z6)
long=hole_moment(P,256,z)
show('Z(2^130) fourth moment',short,'.00001')
show('Z(M) order 256',long,'.07')

def graph(zz,t):
    v=zz/2**33;et=t.exp()
    gain=43*et**2/2**33+1610*et**3/2**66
    lam=I('4.5')*(1+gain)*et*zz**2
    d=9*et**3*v
    assert d.b<Decimal('.001')
    return 43*zz*(et-1)+1610*v*(et-1)**2+lam*et*(1+2*d*(1+et)/(1-d))+10*et**3*v
risks=initial+short+long+I('.002')
for bit,k,u,T,t,zz in [(128,179,I(68),199,I(3),z6),(212,221,mu,235,I('6.34'),z)]:
    pref=I(1)
    if bit==212:
        um=u/(1-hcap);q=(-t).exp()*k/um
        pref=(rate(k,u)-rate(k,um)).exp()/(2*pi*k).sqrt()*(1/(1-um/(k+1))+q/(1-q))
    r=pref*2**bit*(-rate(k,u)-(T-2-k)*t+graph(zz,t)).exp()
    show('repair cap at '+str(bit),r,'.68' if bit==212 else '2e-12')
    risks+=r
tw=(I(76)/I('8.3')).log()
window=17*I(M).sqrt()*(-76*tw+I('8.3')*(tw.exp()-1)+6*z*((2*tw).exp()-1)).exp()
show('all repair windows',window,'2e-9')
risks+=window
for L,k,u,ell in [(2*M,225,(mu*late_u).sqrt()+I('.002'),9),(2**256,276,I('65.503'),2)]:
    if ell>2:
        q=2*I(L-M)*(I(M)/(L-M)).sqrt()**ell
    else:
        q=I(180)*M
    r=q*(-rate(k,u)).exp()*(2*I(1).exp()*coeff(late_u)*z/ell)**ell
    show('late repairs at '+str(k),r,'.0001')
    risks+=r

# On M..2^512, every retained end exceeds 2^64; every coefficient itself is >=c_65.
s=256
late_loss=xi+I(2*(s-1)*8)/2**32
b=bd(M,'65.5',2**64)
assert b.a>Decimal('65.49')
for bit,goal in [(256,'2.2e-18'),(512,'9.5e-9')]:
    mean=8*(1+2**(bit//8))*(-(1-late_loss)*b).exp()
    denom=I(goal)-(s-1)*(-I(7)/8*I(M).log()).exp()
    r=(mean/denom)**s
    print('weighted sum through 2^'+str(bit),'moment mean upper',f'{mean.b:.10g}','budget',goal)
    show('weighted budget failure',r,'.09')
    risks+=r
show('joint failure',risks,'.658')
