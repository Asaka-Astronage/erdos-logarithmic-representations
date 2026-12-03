"""Outward verification for a gridded estimate of initial repair interactions."""
from decimal import Decimal
from check_shell_intervals import I, rate, coeff, bd, cap, pi, show

print('WIDE REPAIR CERTIFICATE')
P=212
M=2**P
mu=I(82)
late=I('65.5')
xi=I('.00740')
parts=[(8,105,I(60),I(60)),(16,121,I(60),I(60)),(32,141,I(60),I(60)),(64,166,I(60),I(60)),
       (128,179,I(68),I(68)),(213,221,mu,mu),(256,225,(mu*late).sqrt(),mu),(512,276,I('65.501'),mu)]
loss=sum((1+4*coeff(peak)*I(2**bit).sqrt())*(cap(k-1,u) if bit>=213 else 1)*(-rate(k-1,u)).exp() for bit,k,u,peak in parts)
loss+=2*(2**16+100)*(-rate(74,'8.3')).exp()
show('wide insertion',loss,xi.a)
assert (late+2*(coeff(mu)*coeff(late)-coeff(late)**2)*((I(M)/2**256).sqrt()*2)).b<Decimal('65.501')
# For 0<=v<=1/2, asin(v)<=2v.
short_loss=xi+I(6*8)/2**28
s=256
adj=xi+I(2*(s-1)*8)/2**28
initial=sum(n*(-(1-xi)*b).exp() for n,b in [(1523,12),(2**16,I('47.64')),(2**32,I('55.21')),(2**70,I('59.70'))])
small=sum(2*I(2**bit).sqrt()*(-(1-short_loss)*bd(2**start,u,2**cut)).exp()
          for bit,start,u,cut in [(88,70,60,56),(134,88,68,64)])
short_risk=(small/(I('1e-8')-I(3)/2**35))**4
show('short fourth moment through 2^134',short_risk,'.01')
q=(-(1-adj)*bd(2**150,82,2**128)).exp()
early=sum(2*I(2**bit).sqrt()*(-(1-adj)*bd(2**start,u,2**cut)).exp()
          for bit,start,u,cut in [(88,70,60,56),(150,88,68,64)])
assert q.b<Decimal('4.71954e-36') and early.b<Decimal('3.75279e-7')
assert coeff(mu).b<Decimal('7.22516')
B=64
w=I(31)/32
c=coeff(mu)
z=[]
for i in range(B):
    # Half-open integer bin. Its leftmost integer costs at most one extra weight.
    base=2*I(M//B).sqrt()*(I(i+1).sqrt()-I(i).sqrt())*q
    z.append(I('1.06')*(base+(early if i==0 else I(0))+I(1)/2**35*q)+I(255)/2**35)
Z=sum(z)
show('total gridded weight',Z,'.00084')
# F(x) is increasing up to x=63/64, then decreasing. Both arguments below are exact rationals.
from fractions import Fraction
peak=Fraction(63,64)
def fi(t):return I(t.numerator)/t.denominator
Fcache={}
def envelope(t):
    if t not in Fcache:
        a=fi(max(Fraction(0),t-Fraction(1,64)))
        b=fi(max(Fraction(0),t-peak))
        az=I(0) if a.b<Decimal('1e-50') else a.sqrt()
        bz=I(0) if b.b<Decimal('1e-50') else b.sqrt()
        Fcache[t]=4*c/w*(az-bz)+I('.03')
    return Fcache[t]
peak_load=Decimal('0')
for j in range(2*B):
    ans=I(0)
    for i in range(B):
        amin=Fraction(j,i+1)
        amax=Fraction(j+1,i) if i else peak+1000
        t=max(amin,min(peak,amax))
        ans+=z[i]*envelope(t)
    peak_load=max(ans.b,peak_load)
load=I(peak_load)
show('kernel-weighted interaction',load,'.0132')
# All intervals associated to (n,h) have binomial variance at most 15 sqrt(h).
# An excess .01 sqrt(h) suffices even at shortest allowed h, by Bernstein.
assert (1024*I(2).log()-I('.0001')*2**35/31).b<I('.001').log().a
# Keep the old upper constants for edges, double coincidences and single-site events.
def graph(zz,linear,t):
    et=t.exp();v=zz/2**35
    gain=43*et**2/2**35+1610*et**3/2**70
    lam=I('4.5')*(1+gain)*et*zz**2
    d=9*et**3*v
    assert d.b<Decimal('.001') and (9*(1+gain)).b<10
    return linear*(et-1)+1610*v*(et-1)**2+lam*et*(1+2*d*(1+et)/(1-d))+10*et**3*v
risks=initial+short_risk+I('.003')+B/I('1.06')**s
for bit,k,u,T,t,zz,linear in [(128,179,I(68),199,I(3),I('1e-8'),I('43e-8')),(213,221,mu,235,I('6.45'),Z,load)]:
    pref=I(1)
    if bit==213:
        um=u/(1-I('1e-12'));rr=(-t).exp()*k/um
        pref=(rate(k,u)-rate(k,um)).exp()/(2*pi*k).sqrt()*(1/(1-um/(k+1))+rr/(1-rr))
    r=pref*2**bit*(-rate(k,u)-(T-2-k)*t+graph(zz,linear,t)).exp()
    show('wide repaired cap '+str(bit),r,'.45')
    risks+=r
tw=(I(76)/I('8.3')).log()
risks+=17*I(M).sqrt()*(-76*tw+I('8.3')*(tw.exp()-1)+6*Z*((2*tw).exp()-1)).exp()
for L,k,u,ell in [(2*M,225,(mu*late).sqrt()+I('.002'),9),(2**256,276,I('65.503'),2)]:
    size=2*I(L-M)*(I(M)/(L-M)).sqrt()**ell if ell>2 else I(180)*M
    r=size*(-rate(k,u)).exp()*(2*I(1).exp()*coeff(late)*Z/ell)**ell
    show('wide late '+str(k),r,'.02')
    risks+=r
late_adj=xi+I(2*(s-1)*8)/2**32
b=bd(M,'65.5',2**64)
for bit,goal in [(256,'2.1e-18'),(512,'9.0e-9')]:
    mean=8*(1+2**(bit//8))*(-(1-late_adj)*b).exp()
    denom=I(goal)-(s-1)*(-I(7)/8*I(M).log()).exp()
    r=(mean/denom)**s
    show('wide cost '+str(bit),r,'.02')
    risks+=r
show('all wide risks',risks,'.045')
