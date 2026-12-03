"""Exploratory Abel averages for finite integer sets and two fixed window widths."""
import math
import numpy as np

def stats(label, u):
    points=np.where(u)[0]
    r=np.zeros(len(u),dtype=np.int64)
    # Each index in one such vector is distinct.
    for a in points:
        b=points[:np.searchsorted(points,len(r)-a)]
        r[a+b]+=1
    for n in [512,2048,8192,32768]:
        w=np.exp(-np.arange(len(u))/n)/n
        mean=np.dot(w,r)
        c=math.sqrt(n)*np.dot(w,u)
        for h in [16,128]:
            br=np.convolve(r,np.ones(h)/h,'valid')
            bu=np.convolve(u,np.ones(h)/h,'valid')
            # The shift from the forward average to the Fejer energy is
            # asymptotically negligible for fixed h; these are finite proxies.
            q=np.dot(w,r*r)-np.dot(w[:len(br)],br*br)
            ch=c-math.sqrt(n)*np.dot(w[:len(bu)],bu*bu)
            print(label,n,h,f"m={mean:.5f} Cproxy={q/ch**2:.5f} zero={np.dot(w,r==0):.4f}")
    print(label,"hist", np.bincount(r[32768:65536]).tolist()[:26])

if __name__=="__main__":
    size=2**19
    j=np.arange(size)
    rng=np.random.default_rng(90013)
    stats("Bernoulli",rng.random(size)<2/np.sqrt(np.pi*np.maximum(1,j)))
    odds=sum(1<<(2*i+1) for i in range(10))
    evens=odds//2
    stats("base4",(j&odds==0)|(j&evens==0))
