"""Direct character sums, completed Gauss sums, and one-orbit tail Parseval."""
import cmath,json,math,random
e=lambda x:cmath.exp(2j*math.pi*x)
for p in (5,7,13,23,37):
    root=[e(k/p) for k in range(p)]
    mxx=0.;err=0.;tail_err=0.;uniform=0.
    for a in {1,2,3}:
      c=3%p
      for m in range(1,p):
        th=m/p;u=-pow(4*m*a,-1,p)%p;G=sum(root[m*a*x*x%p] for x in range(p))
        assert abs(abs(G)-p**.5)<1.e-9
        ts=list(range(-p//2+1,p//2+1));R=max(1,p//5)
        cs={t:sum(e((th-t)*x/p) for x in range(p))/p for t in ts}
        tails=0.
        for h in range(p):
            v=(2*u*(h+c*m))%p
            actual=sum(root[(m*a*x*x+(h+c*m)*x)%p]*e(th*x/p) for x in range(p))
            phased=actual/(G*root[u*(h+c*m)**2%p]);mxx=max(mxx,abs(phased))
            pred=sum(cs[t]*root[(u*t*t+v*t)%p] for t in ts)
            tails+=abs(sum(cs[t]*root[(u*t*t+v*t)%p] for t in ts if abs(t)>R))**2
            err=max(err,abs(pred-phased))
        tail_err=max(tail_err,abs(tails/p-sum(abs(s)**2 for t,s in cs.items() if abs(t)>R)))
    assert err<1.e-9 and tail_err<1.e-9
    print(json.dumps(dict(p=p,max_scaled=mxx,completion_error=err,tail_parseval_error=tail_err)))
rng=random.Random(52212);mx=0.;cases=0
for q in (1,2,3,5,16,23,31):
 for _ in range(12):
    u=rng.randrange(q)/q + rng.choice([0,1e-8,3e-6,.001])
    v=rng.randrange(q)/q + rng.choice([0,1e-7,.0003,.01])
    parts=0j
    for t in range(1,4097):
        parts+=e(u*t*t)*(2j*math.sin(2*math.pi*v*t))/t
        mx=max(mx,abs(parts))
    cases+=1
print(json.dumps(dict(hilbert_sum_examples=cases,max_cutoff=4096,observed_maximum=mx)))
