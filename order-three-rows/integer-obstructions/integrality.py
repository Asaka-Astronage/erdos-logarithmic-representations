"""Integer-energy, binary carries, and joint witness tests. No SAT oracle required."""
import itertools
import json
import math
from collections import Counter
from pathlib import Path

import numpy as np
from scipy.integrate import quad

HERE = Path(__file__).resolve().parent
KNOWN = [(2,4,[0,1,3]), (3,10,[0,1,2,5,8]),
         (4,45,[0,1,2,4,5,7,11,16,19,24,32,40]),
         (5,59,[0,1,2,3,5,6,11,14,18,24,31,38,45,52])]


def prefix(k, seed, limit=1200):
    rng = np.random.default_rng(seed)
    points = np.array([0], dtype=int)
    r = np.zeros(2*limit+1, dtype=int)
    r[0] = 1
    while True:
        holes = np.flatnonzero(r[:limit+1] == 0)
        if not len(holes):
            return limit, points.tolist()
        n = int(holes[0])
        options = list(n-points[points <= n]) + ([n//2] if n%2==0 else [])
        best, selected = -1,None
        for x in sorted(set(options)-set(points)):
            sums = x+points
            if r[2*x] >= k or r[sums].max()+2 > k:
                continue
            future = sums[(sums>=n)&(sums<=min(limit,2*n+8))]
            score = np.count_nonzero(r[future]==0) + rng.random()*3
            if score>best:
                best,selected=score,int(x)
        if selected is None:
            return n-1, points.tolist()
        r[selected+points] += 2
        r[2*selected] += 1
        points=np.sort(np.append(points,selected))


def carry(a,b):
    return (a+b)^a^b   # bit i records carry IN to bit i


def run(c):
    length=0
    while c:
        c &= c<<1
        length+=1
    return length


def bin_lower(total,bins):
    q,r=divmod(total,bins)
    return (bins-r)*q*q+r*(q+1)**2


def gadget(word, old):
    # Offsets after pair addition are in [0, 2*len(word)]; base 5 separates signatures.
    scale=4*(max(old,default=0)+len(word)+1)
    centers=[j for j,v in enumerate(word) for _ in range(v//2)]
    offsets=[scale*5**i for i in range(len(centers))]
    t=8*(offsets[-1]+scale)
    aset=set(old)
    for d,j in zip(offsets,centers):
        aset.update([t+d,t-d+j])
    r=Counter(x+y for x in aset for y in aset)
    assert [r[2*t+j] for j in range(len(word))] == list(word)
    oldr=Counter(x+y for x in old for y in old)
    assert all(r[n]==v for n,v in oldr.items())
    assert all(v<=2 for n,v in r.items() if n not in oldr and not 2*t<=n<2*t+len(word))
    assert max(r.values())<=max([2,*word,*oldr.values()])
    return len(aset), (2*t).bit_length()


def audit(k,n,p):
    points=np.array(p)
    sums=(points[:,None]+points).ravel()
    r=np.bincount(sums,minlength=2*n+1)
    diffs=(points[:,None]-points).ravel()
    d=np.bincount(diffs[diffs>0],minlength=n+1)
    size=len(p)
    energy=int(r@r)
    assert r[:n+1].min()>=1 and r.max()<=k
    assert d.sum()==size*(size-1)//2 and energy==size**2+2*int(d@d)
    lower=size**2+2*bin_lower(int(d.sum()),n)
    upper=k*size**2+2*int(r[:n+1].sum())-2*k*(n+1)+(k-1)*size
    assert lower<=energy<=upper
    words=[Counter() for _ in range(n+1)]
    for a,b in itertools.combinations_with_replacement(p,2):
        if a+b<=n:
            words[a+b][carry(a,b)]+=1
    ent=[sum(-v/sum(w.values())*math.log2(v/sum(w.values())) for v in w.values()) for w in words]
    unavoidable=[min(run(c) for c in w) for w in words]
    # Add a remote endpoint word to the actual finite basis.
    ext=gadget((8,2,8,8,2,2),p)
    return dict(k=k,n=n,points=p,actual_cap=int(r.max()),energy=energy,lower=lower,upper=upper,
                carry_entropy_mean=float(np.mean(ent)),carry_entropy_max=max(ent),
                max_unavoidable_run=max(unavoidable),extension_size=ext[0])


def fractional():
    rows=[]
    for n in (32,128,512,2048):
        w=np.ones(n+1)
        for j in range(1,n+1):
            w[j]=w[j-1]*(2*j-1)/(2*j)
        r=np.convolve(w,w)
        assert np.max(abs(r[:n+1]-1))<1e-10
        mass=w.sum()
        # Formal substitution into the binary bound (invalid for weights).
        t=mass*(mass-1)/(2*n)
        b=math.floor(t)
        fake=mass**2+2*n*(b*b+(2*b+1)*(t-b))
        rows.append(dict(n=n,mass=float(mass),energy=float(r@r),binary_lower=float(fake)))
    c=4/math.sqrt(math.pi)
    def penalty(u):
        v=c*c/2*u
        frac=v-math.floor(v)
        return 2*frac*(1-frac)*2*math.tanh(u)/math.cosh(u)**2
    step=2/(c*c)
    correction=sum(quad(penalty,i*step,(i+1)*step)[0] for i in range(70))
    return dict(weights=rows,c=c,endpoint_lower=c*c+c**4*math.log(2)+correction,
                rounding=correction,endpoint_prefix_energy=24,endpoint_upper=8*c*c-8)


def controls():
    # Projected carry-word capacity at each target for distinct, unordered witnesses.
    capacities=[]
    for n in range(256,1537):
        hist=Counter(carry(a,n-a) for a in range((n+1)//2))
        capacities.append(max(hist.values()))
    mersenne=[2**j-1 for j in range(1,25)]
    cross=Counter(a+b for a in mersenne for b in mersenne)
    assert max(cross.values())==2
    for t in range(2,25):
        n=2**t
        words={carry(a,n-a) for a in mersenne if n-a in mersenne}
        assert cross[n]==2 and len(words)==1 and run(words.pop())==t
    lengths={}
    for w in range(1,9):
        vals=[gadget(word,[]) for word in itertools.product((2,8),repeat=w)]
        lengths[w]=dict(words=len(vals),max_target_bits=max(x[1] for x in vals))
    return dict(min_one_word_capacity=min(capacities),mersenne_cap=max(cross.values()),
                largest_carry_run=24,endpoint_words=lengths)


if __name__=='__main__':
    rows=[audit(*x) for x in KNOWN]
    for k in (8,9,10):
        n,p=max((prefix(k,seed) for seed in range(32)),key=lambda pair:pair[0])
        rows.append(audit(k,n,p))
    result=dict(bases=rows,energy=fractional(),local=controls())
    (HERE/'integrality.json').write_text(json.dumps(result,indent=1))
