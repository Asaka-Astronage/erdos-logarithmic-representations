"""Find common-target certificates against two choices per label with exact coordinates."""
import json
import math
import random
from collections import Counter
from itertools import product
from check_geometry import make
from check_singer import Field,singer_orbit


def menus(pdegree):
    f=Field(2,pdegree)
    q=f.q
    full,_=singer_orbit(f,301130)
    m=q*q+q+1
    # Use the F_q-line {t+theta}; projective infinity is the point of 1.
    label={t:(-full[f.project((t,1,0))])%m for t in range(q)}
    label[q]=(-full[(1,0,0)])%m
    p=set(label.values())
    shift=next(s for s in range(m) if {(2*x+s)%m for x in p}==p)
    options={label[t]:((2*label[t]+shift)%m,(2*label[(t^1) if t<q else q]+shift)%m)
             for t in range(q+1)}
    assert all({v[j] for v in options.values()}==p for j in (0,1))
    for j in (0,1):
        low=Counter((u+pair[j]-v)%m for v,pair in options.items() for u in p)
        assert max(low.values())<=6
    return m,p,options


def certificate(m,p,options,trials,seed):
    rnd=random.Random(seed)
    pair={}
    for u in p:
        for x in p:
            pair.setdefault((u+x)%m,[]).append((x,u))
    best=()
    for _ in range(trials):
        a,b=rnd.randrange(m),rnd.randrange(m)
        covers=[]
        for v,(o0,o1) in options.items():
            if o0==o1:
                continue
            alternatives=[]
            for o in (o0,o1):
                alternatives.append([(x,h,u,z) for x,u in pair.get((a-o+v)%m,())
                                    for h,z in pair.get((b-u-o)%m,())])
            pool=[(v,y0,y1) for y0 in alternatives[0] for y1 in alternatives[1]
                  if y0[0]!=y1[0] and y0[1]!=y1[1]]
            if pool:
                covers.append(pool)
        rnd.shuffle(covers)
        used_x,used_h,found=set(),set(),[]
        for pool in covers:
            avail=[w for w in pool if all(y[0] not in used_x and y[1] not in used_h for y in w[1:])]
            if avail:
                chosen=rnd.choice(avail)
                found.append(chosen)
                for x,h,u,z in chosen[1:]:
                    used_x.add(x);used_h.add(h)
        if len(found)>len(best):
            best=found
            best_target=(a,b)
    if not best:
        return dict(robust_count=0)
    a,b=best_target
    assignment={x:h for v,y0,y1 in best for x,h,u,z in (y0,y1)}
    assert len(assignment)==len(set(assignment.values()))==2*len(best)
    for v,y0,y1 in best:
        for o,(x,h,u,z) in zip(options[v],(y0,y1)):
            assert assignment[x]==h and (x+u+o-v)%m==a and (z+h+u+o)%m==b
    remaining=sorted(p-set(assignment))
    assignment.update(zip(remaining,sorted(p-set(assignment.values()))))
    assert set(assignment)==set(assignment.values())==p
    if len(p)<=10:
        d={(x,(z+assignment[x])%m) for x in p for z in p}
        labels=sorted(options)
        for bits in product((0,1),repeat=len(labels)):
            selected={(v,options[v][j]) for v,j in zip(labels,bits)}
            s={((u+o-v)%m,(u+o)%m) for v,o in selected for u in p}
            assert sum(((a-x)%m,(b-h)%m) in s for x,h in d)>=len(best)
    return dict(robust_count=len(best),target=[a,b],old_permutation_sha_input=[assignment[x] for x in sorted(p)],
                fixed_choices=[[v,*y0,*y1] for v,y0,y1 in best])


if __name__=='__main__':
    for degree in (2,3,4,5,6,7):
        m,p,o=menus(degree)
        row=certificate(m,p,o,400,6671)
        print(json.dumps(dict(q=2**degree,modulus=m,seed=6671,trials=400,**row)),flush=True)
