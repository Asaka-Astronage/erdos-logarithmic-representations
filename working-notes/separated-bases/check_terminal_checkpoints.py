"""Exact minimum number of tested target integers certifying a hole quota in the small tree."""
from functools import lru_cache
from itertools import combinations,product
from exact_small_tree import local


def family(base):
    families=[];n=16*base;alltargets=(1<<n)-2
    for j in range(base):
        group=[]
        for row in local(True):
            pts=[j+base*x for x in row];bits=sum(1<<p for p in pts); selfsum=0
            for x in pts:selfsum|=bits<<x
            group.append((bits,selfsum,pts))
        families.append(group)
    holes=set()
    for pick in product(*families):
        hit=prior=0
        for b,s,pts in pick:
            hit|=s
            for x in pts:hit|=prior<<x
            prior|=b
        holes.add(alltargets&~hit)
    return alltargets,holes


def min_tests(U,holes,k):
    # Any hole set already containing a smaller hole set can be discarded.
    core=[]
    for m in sorted(holes,key=int.bit_count):
        if not any(x&m==x for x in core):core.append(m)
    forced=0
    for h in core:
        if h.bit_count()==k:forced|=h
    order=sorted((i for i in range(U.bit_length()) if U>>i&1),
                 key=lambda i:-sum(1/h.bit_count() for h in core if h>>i&1))
    idx={i:j for j,i in enumerate(order)}
    best=U;calls=0;seen=set()
    def search(chosen,avail):
        nonlocal best,calls
        calls+=1
        if chosen.bit_count()>=best.bit_count() or (chosen,avail) in seen:return
        seen.add((chosen,avail))
        constraints=[]
        for h in core:
            d=k-(h&chosen).bit_count()
            if d<=0:continue
            s=h&avail
            if s.bit_count()<d:return
            if s.bit_count()==d:
                search(chosen|s,avail&~s);return
            constraints.append((s,d))
        if not constraints:best=chosen;return
        constraints.sort(key=lambda sd: (sd[0].bit_count()-sd[1],sd[0].bit_count()))
        used=0;lb=chosen.bit_count()
        for s,d in constraints:
            if not s&used:lb+=d;used|=s
        if lb>=best.bit_count():return
        small,d=constraints[0]
        options=sorted((i for i in order if small>>i&1),key=idx.get)
        # The first selected element in this ordered deficient constraint is unique.
        for i in options[:len(options)-d+1]:
            bit=1<<i;avail^=bit;search(chosen|bit,avail)
    search(forced,U&~forced)
    vals=[i for i in range(1,U.bit_length()) if best>>i&1]
    assert min((m&best).bit_count() for m in holes)>=k
    return len(core),calls,vals


if __name__=='__main__':
    for base,k in ((1,6),(2,3)):
        U,H=family(base);core,states,pts=min_tests(U,H,k)
        print('terminal, quota, distinct hole sets, minimal hole sets, search states, minimum test size, tested integers',16*base,k,len(H),core,states,len(pts),pts)
