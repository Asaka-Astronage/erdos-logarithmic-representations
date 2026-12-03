"""Exploratory finite experiments only. All arrays are in memory."""
import math
import random
from collections import Counter
from fractions import Fraction
import numpy as np

rng = np.random.default_rng(10309)

def summarize(r):
    n = len(r)
    m = Fraction(sum(r),n)
    V = sum((x-m)**2 for x in r)/n
    return f"m={m} Ccyc={float(V/m):.6f} levels={dict(sorted(Counter(r).items()))}"

def cyclic(p, k, steps, seed):
    gen=random.Random(seed)
    a=set(gen.sample(range(p),k))
    r=[0]*p
    for x in a:
        for y in a:
            r[(x+y)%p]+=1
    print("random",p,k,summarize(r))
    # Distance to the endpoint law, with a larger penalty for a hole.
    def cost(t): return min((t-2)**2,(t-8)**2)+12*(t==0)
    score=sum(map(cost,r))
    best=(score, r[:], a.copy())
    for it in range(steps):
        x=gen.choice(sorted(a))
        y=gen.randrange(p)
        if y in a: continue
        diff=Counter()
        for v in a-{x}:
            diff[(v+x)%p]-=2
            diff[(v+y)%p]+=2
        diff[(2*x)%p]-=1
        diff[(2*y)%p]+=1
        delta=sum(cost(r[j]+v)-cost(r[j]) for j,v in diff.items())
        temp=0.15+6*(1-it/steps)**2
        if delta<=0 or gen.random()<math.exp(-delta/temp):
            for j,v in diff.items(): r[j]+=v
            a.remove(x)
            a.add(y)
            score+=delta
            if score<best[0]: best=(score,r[:],a.copy())
    checked=[0]*p
    for x in best[2]:
        for y in best[2]: checked[(x+y)%p]+=1
    assert checked==best[1]
    print("searched",p,k,summarize(checked),"A=",sorted(best[2]))

def gaussian(d, samples):
    cs=np.array([math.comb(2*i,i)/4**i for i in range(d+1)])
    a=(rng.normal(size=(samples,d+1))+1j*rng.normal(size=(samples,d+1)))*np.sqrt(cs/2)
    for k in [0,4,16,32]:
        b=(a[:,:k+1]*a[:,k::-1]).sum(1)
        print("Gaussian truncation",k,round(np.mean(np.abs(b)**2),6))
    # Same second and fourth moments, different sixth moments, at z=0.
    amp2=2*rng.binomial(1,.5,samples)
    print("two radii", [round(np.mean(amp2**j),6) for j in [1,2,3]])
    print("Gaussian", [round(np.mean(np.abs(a[:,0])**(2*j)),6) for j in [1,2,3]])

def geometric(h):
    u=(np.arange(8192)+.5)*h/8192
    x=np.exp(u[:,None]+h*np.arange(-100,6))
    w=x**.5*np.exp(-x)
    C=np.mean(2*w.sum(1)**2-(w*w).sum(1))/np.mean(w.sum(1))**2
    print("geometric grid",h,"C",round(C,9))

def eta():
    # Hyperbolic area on the usual modular fundamental domain:
    # x=sin(t), t uniform on [-pi/6,pi/6], y=cos(t)/u, u uniform (0,1).
    N=512
    t=np.pi/6*((np.arange(N)+.5)*2/N-1)
    x=np.sin(t)[:,None]
    y=np.cos(t)[:,None]/((np.arange(N)+.5)/N)
    q=np.exp(2j*np.pi*x-2*np.pi*y)
    p=np.prod([abs(1-q**j)**2 for j in range(1,6)],axis=0)
    t=np.sqrt(y)*np.exp(-np.pi*y/6)*p
    print("eta finite quadrature",t.mean(),(t*t).mean(),(t*t).mean()/t.mean()**2)

if __name__=="__main__":
    gaussian(32,30000)
    for h in [1,2,4,5,6]: geometric(h)
    eta()
    for p,k in [(31,11),(67,16),(127,23)]: cyclic(p,k,12000,2213+p)
