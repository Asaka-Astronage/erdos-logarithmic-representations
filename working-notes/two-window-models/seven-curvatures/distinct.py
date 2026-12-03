"""Seven different quadratic coefficients, ordinary integer sums and donor transfers."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product

from check import pair_counts


def interval(p, a, b):
    return [i for i in range(p) if a*p <= 100*i <= b*p]


def curve(p, coeff, scale, indices, phase):
    return {i: 4*p*i+(scale*coeff*i*i+phase)%p for i in indices}


def sums_dict(a,b):
    sums = defaultdict(list)
    for i,x in a.items():
        for j,y in b.items():
            sums[x+y].append((i,j))
    assert max(map(len,sums.values()),default=0)<=2
    return sums


def geometry(p, scale):
    a = curve(p,3,scale,interval(p,10,62),p//2)
    b = curve(p,1,scale,interval(p,63,94),p//2)
    vi = interval(p,20,32)+interval(p,50,58)+interval(p,64,77)
    v = curve(p,2,scale,vi,p//2)
    raw_d = sums_dict({i:-x for i,x in b.items()},v)
    doubles = {d:tuple(sorted(i for i,k in reps)) for d,reps in raw_d.items() if len(reps)==2}
    assert len(set(doubles.values()))==len(doubles)
    conflicting = set(doubles.values())
    target = {}
    for s,reps in sums_dict(a,b).items():
        if len(reps)!=2:
            continue
        t = sum(reps[0])
        pair = tuple(sorted(i for j,i in reps))
        if 90*p<=100*t<=99*p and max(j for j,i in reps)*100<=44*p and pair not in conflicting:
            target[s]=pair
    three = {}
    for f,reps in sums_dict(a,v).items():
        if len(reps)!=2:
            continue
        j,k = sorted(i for i,m in reps)
        if 100*j<=44*p and 100*k>=51*p:
            three[f]=reps
    return a,b,v,target,three,doubles


def shared_records(target,three,doubles):
    by_index=defaultdict(list)
    for d,anchors in doubles.items():
        for i in anchors:
            by_index[i].append(d)
    return [(s,d,s+d) for s,anchors in target.items() for i in anchors for d in by_index[i]
            if s+d in three]


def best_shift(p,wanted,two):
    # Differences with the most votes; direct intersections verify the result.
    if not wanted:
        return 0
    votes=Counter(x-y for x in wanted for y in two)
    shift=votes.most_common(1)[0][0]
    assert abs(shift)<=8*p*p
    return shift


def run(p):
    candidates=(1,2,3,5,7,11,p//3,p//2)
    def score(scale):
        _,_,_,s,f,d=geometry(p,scale)
        return len(shared_records(s,f,d))
    scale=max(candidates,key=score)
    a,b,v,targets,triple,doubles=geometry(p,scale)
    raw=shared_records(targets,triple,doubles)
    other=[curve(p,c,scale,range(p),p//2) for c in (4,5,6,7)]
    aux_s,aux_f=sums_dict(*other[:2]),sums_dict(*other[2:])
    s2={x for x,rep in aux_s.items() if len(rep)==2}
    f2={x for x,rep in aux_f.items() if len(rep)==2}
    ts=best_shift(p,{s for s,d,f in raw},s2)
    alive=[r for r in raw if r[0]-ts in s2]
    tf=best_shift(p,{f for s,d,f in alive},f2)
    target={s:ij for s,ij in targets.items() if s-ts in s2}
    selected_f={f for f in triple if f-tf in f2}
    shared=[(s,d,f) for s,d,f in alive if f in selected_f]
    assert len(shared)==len(set(shared))
    if not target:
        print(p,scale,"no S",len(raw))
        return

    width=128*p*p
    params=[(1000,0,0,a),(1000,1,0,b),(2300,0,0,v),(745,0,ts,other[0]),
            (1255,1,0,other[1]),(1501,0,tf,other[2]),(1799,0,0,other[3])]
    points={c*width+8*(u+t)+tag for c,tag,t,z in params for u in z.values()}
    ordered=sorted(points)
    old=pair_counts(ordered)
    diff_count=Counter(y-x for x,y in combinations(ordered,2))
    assert max(old.values())==4 and max(diff_count.values())<=98
    assert max(2*m+int(n%2==0 and n//2 in points) for n,m in old.items())<=8
    # An upper bound on every 2+2 choice, using all points to receive it.
    arrivals=[]
    for pool in ([1000*width+1+8*u for u in b.values()],
                 [1255*width+1+8*u for u in other[1].values()]):
        arrivals.append(Counter(z-y for y in pool for z in points if z>y))
    assert all(sum(min(2,column[d]) for column in arrivals)<=2
               for d in arrivals[0].keys() | arrivals[1].keys())
    q_candidates=len(b)*(len(b)-1)//2
    by_cut={}
    full_transfers=0
    bad_quads=0
    all_edges=0
    with_edges=0
    seed_sets=[set() for _ in range(3)]
    disjoint=0
    for tri in shared:
        if not any(t in seen for t,seen in zip(tri,seed_sets)):
            for val,seen in zip(tri,seed_sets):
                seen.add(val)
            disjoint+=1
    # The target list, each true donor's four high points, and all receiving cuts.
    donors={}
    for s,ij in target.items():
        roots=[1000*width+1+8*b[i] for i in ij]
        roots.extend(1255*width+1+8*other[1][l] for k,l in aux_s[s-ts])
        donors[s]=tuple(sorted(roots))
    for off,roots in donors.items():
        s=2000*width+1+8*off
        cut=s//2+1
        high=frozenset(x for x in points if cut<=x<4*cut)
        if high not in by_cut:
            by_cut[high]=pair_counts(high)
        orig=by_cut[high]
        assert old[s]==4 and all(s-y in points and y in high for y in roots)
        assert all(orig[3300*width+8*f]==3 and old[3300*width+8*f]==4 for f in selected_f)
        pairs={ij for d,ij in doubles.items() if off+d in selected_f}
        all_edges+=len(pairs)
        with_edges+=bool(pairs)
        # An independent check counts all candidate arrivals into actual selected rows.
        hit=Counter()
        for y in b.values():
            low=s-(1000*width+1+8*y)
            for z in v.values():
                actual=low+2300*width+8*z
                if (actual-3300*width)//8 in selected_f:
                    hit[actual]+=1
        assert sum(m==2 for m in hit.values())==len(pairs) and max(hit.values(),default=0)<=2
        if pairs:
            i,j=next(iter(pairs))
            q=[1000*width+1+8*b[u] for u in (i,j)]
            q += [1255*width+1+8*other[1][u] for u in (0,1)]
            real_lows={s-y for y in q}
            new_counts=Counter(x+y for x,y in product(real_lows,high))
            assert new_counts[s]==4
            assert any(orig[3300*width+8*f]+new_counts[3300*width+8*f]==5
                       for f in selected_f)
        cnt_c=len(other[1])
        bad_quads+=len(pairs)*cnt_c*(cnt_c-1)//2
        # Directly check the whole donor-transfer matrix on small samples of the family.
        if p<=251:
            for donated in donors.values():
                lows={s-y for y in donated}
                assert len(lows)==4 and all(0<=x<cut for x in lows)
                add=Counter(x+y for x,y in product(lows,high) if 2*cut<=x+y<4*cut)
                assert not any(orig[n]<=3 and orig[n]+m>4 for n,m in add.items())
                full_transfers+=1
    print(p,scale,len(points),max(diff_count.values()),len(raw),ts,tf,len(target),len(selected_f),
          len(doubles),len(shared),disjoint,all_edges,with_edges,bad_quads,full_transfers,
          len(target)**2,q_candidates,flush=True)


if __name__=="__main__":
    centres=(745,1000,1255,1501,1799,2300)
    ways=Counter(a+b for a,b in combinations_with_replacement(centres,2))
    assert {s for s,c in ways.items() if c>1}=={2000,3300}
    assert min(b-a for a,b in zip(sorted(ways),sorted(ways)[1:]))>=9
    assert min(abs(c-s) for c in centres for s in ways)>=11
    print("p lambda |P| max-b raw-seeds ts tf |S| |F| |D| seeds disjoint triangles s-with-edge failing-four direct-transfers all-transfers B-pairs")
    for p in (43,67,101,127,181,251):
        run(p)
