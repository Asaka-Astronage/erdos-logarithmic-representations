"""Produce checked common-target certificates for four or eight choices at each label."""
import json
import random
from check_singer import Field,singer_orbit


def best_bit(intersections,rng):
    # Bit-sliced simultaneous popcounts in all target positions.
    bits=[]
    for term in intersections:
        for k in range(len(bits)):
            term,bits[k]=term&bits[k],term^bits[k]
        bits.append(term)
        while bits and bits[-1]==0:
            bits.pop()
    possible=-1
    for bit in reversed(bits):
        if possible&bit:
            possible &= bit
    if possible==-1:
        return None
    # Either end is a valid maximizer.
    return (possible.bit_length()-1) if rng.randrange(2) else ((possible&-possible).bit_length()-1)


def run(degree,t,trials):
    q=1<<degree
    f=Field(2,degree); m=q*q+q+1
    logs,_=singer_orbit(f,14277)
    labels=[(-logs[f.project((j,1,0))])%m for j in range(q)]+[(-logs[(1,0,0)])%m]
    p=set(labels)
    shift=next(e for e in p if {(2*(x-labels[-1])+e)%m for x in p}==p)
    offset=(shift-2*labels[-1])%m
    menu={labels[i]:tuple((2*labels[i^h]+offset)%m for h in range(t)) for i in range(q)}
    for h in range(t):
        counts=[0]*m
        for v,opts in menu.items():
            for u in p:counts[(u+opts[h]-v)%m]+=1
        assert max(counts)<=6
    pairs={}
    for x in p:
        for u in p:pairs.setdefault((x+u)%m,[]).append((x,u))
    assert max(map(len,pairs.values()))<=2
    bit=sum(1<<x for x in pairs);mask=(1<<m)-1
    def rotate(h):return ((bit<<h)|(bit>>(m-h)))&mask
    rng=random.Random(4009)
    best=[];best_target=None
    for trial in range(trials):
        a=rng.randrange(m)
        eligible=[]
        hitsets=[]
        for v,opts in menu.items():
            chosen=[];used=set()
            for o in opts:
                choices=[z for z in pairs.get((a-o+v)%m,()) if z[0] not in used]
                if not choices:break
                x,u=rng.choice(choices);used.add(x);chosen.append((x,u,o))
            if len(chosen)==t:
                matched=mask
                for x,u,o in chosen:matched &= rotate((u+o)%m)
                if matched:
                    eligible.append((v,chosen));hitsets.append(matched)
        if not eligible:continue
        b=best_bit(hitsets,rng)
        usedx,usedh=set(),set();sol=[]
        ordering=list(range(len(eligible)));rng.shuffle(ordering)
        for i in ordering:
            if not (hitsets[i]>>b)&1:continue
            v,chosen=eligible[i]
            if any(x in usedx for x,u,o in chosen):continue
            right=set();records=[]
            for x,u,o in chosen:
                opts=[r for r in pairs[(b-u-o)%m] if r[0] not in usedh|right]
                if not opts:break
                h,z=rng.choice(opts);right.add(h);records.append((x,h,u,z,o))
            if len(records)==t:
                usedh.update(right);usedx.update(x for x,h,u,z,o in records)
                sol.append((v,records))
        if len(sol)>len(best):best=sol;best_target=[a,b]
    if best:
        a,b=best_target
        assert len({x for v,entries in best for x,h,u,z,o in entries})==t*len(best)
        assert len({h for v,entries in best for x,h,u,z,o in entries})==t*len(best)
        for v,entries in best:
            assert len(entries)==t and {o for x,h,u,z,o in entries}==set(menu[v])
            for x,h,u,z,o in entries:
                assert x in p and h in p and u in p and z in p
                assert (x+u+o-v)%m==a and (h+z+u+o)%m==b
    return dict(q=q,t=t,trials=trials,seed=4009,robust_labels=len(best),target=best_target,labels=best)


if __name__=='__main__':
    for t in (4,8):
        for degree in (3,4,5,6,7,8):
            print(json.dumps(run(degree,t,400)),flush=True)
