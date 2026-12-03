"""Partition all interval exchanges on four/eight points; compare composed folds."""
from itertools import permutations, product, combinations
from collections import Counter
from random import Random


def runs(values):
    """Greedy partition into consecutive runs of slope +1 or -1."""
    n=len(values)
    parts=[]
    lo=0
    while lo<n:
        hi=lo+1
        sign=1
        if hi<n and abs(values[hi]-values[lo])==1:
            sign=values[hi]-values[lo]
            hi+=1
            while hi<n and values[hi]-values[hi-1]==sign:
                hi+=1
        parts.append((lo,hi,sign))
        lo=hi
    return parts


def peak(b):
    return max(Counter(a+c for a in b for c in b).values(),default=0)


def inspect(perms,rng):
    base=list(range(len(perms[0])))
    old_count=1
    budget=1
    for p in perms:
        part=runs(p)
        budget=max(budget,len(part))
        size=len(p)
        assert len(base)==size
        # p maps the right half to the left; it is used here as inverse placement.
        base=base+[base[z] for z in p]
        new_count=len(runs(base))
        # Greedy intervals can only use fewer pieces than a given partition.
        assert new_count <= 2*old_count +len(part)-1
        old_count=new_count
    assert old_count <= budget*2**len(perms)
    a={i for i in range(len(base)) if rng.randrange(3)!=0}
    parts=runs(base)
    obs=[({base[x] for x in range(lo,hi) if x in a},sign,lo) for lo,hi,sign in parts]
    ka=peak(a)
    for (u,s,_),(v,t,_) in combinations(obs,2):
        common=u & v
        if s==t:
            assert 2*peak(common)<=ka
        else:
            assert 2*len(common)<=ka
    return budget, old_count


def main():
    rng=Random(42097)
    best=Counter()
    n=0
    for p,q in product(permutations(range(2)),permutations(range(4))):
        b,z=inspect((p,q),rng);best[b]=max(best[b],z);n+=1
    for q in permutations(range(8)):
        b,z=inspect((q,),rng);best[b]=max(best[b],z);n+=1
    print("all",n,"max_pieces_by_budget",sorted(best.items()))
    for j in (5,7,9):
        vals=[]
        for _ in range(40):
            perms=[]
            for h in range(j-3,j):
                q=1<<h
                cuts=sorted(rng.sample(range(1,q),min(q-1,4)))
                seq=[list(range(lo,hi)) for lo,hi in zip([0]+cuts,cuts+[q])]
                rng.shuffle(seq)
                seq=[x if rng.randrange(2) else x[::-1] for x in seq]
                perms.append([u for s in seq for u in s])
            vals.append(inspect(perms,rng))
        print("random",j,len(vals),max(z for _,z in vals))


if __name__=="__main__":
    main()
