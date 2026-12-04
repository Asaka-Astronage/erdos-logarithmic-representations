from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from functools import lru_cache
from math import comb
from pathlib import Path
import sys
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "shared-splits"))
import bases as et
def cubes(A, block):
    # Every proper cube has a unique minimum after orienting its steps positively.
    A = set(A)
    best = ()
    def extend(vertices, steps, moves, last):
        nonlocal best
        if len(steps) > len(best):
            best = steps
        for j, (h, low, high) in enumerate(moves):
            if block and low <= last:
                continue
            shifted = {v+h for v in vertices}
            if shifted <= A and not shifted & vertices:
                extend(vertices | shifted, steps+(h,), moves[j+1:], high)
    for base in sorted(A):
        moves = [(v-base, ((v^base)&-(v^base)).bit_length()-1,
                  (v^base).bit_length()-1) for v in sorted(A) if v>base]
        extend({base}, (), moves, -1)
    return len(best), best

def et_tests():
    for name, A, N, K in [*et.hard_instances(), *et.toy_class_examples()]:
        print("ET", N, et.rmax(A), cubes(A, True), cubes(A, False),
              max(et.carry_profile(A,t)[0] for t in range(1,N+1)))
    for kind, name, X in et.gate_worlds():
        if kind == 'weights':
            w=[Q(comb(2*(a//2),a//2),4**(a//2)) for a in range(len(X))]
            print(kind, min(et.rho_w(w,n) for n in range(1,201)),max(et.r_w(w,n) for n in range(201)),w[2])
        elif kind == 'N_a2b':
            s=set(X)
            print(kind,max(sum(n-2*b in s for b in X) for n in range(4097)),cubes(X,True))
        elif kind == 'Z':
            sums=Counter(a+b for a in X for b in X)
            print(kind,max(sums.values()), sum(not any(a>=0 and b>=0 and a+b==n for a in X for b in X) for n in range(1,31)))
        else:
            m,A=X
            print(kind,m,max(Counter((a+b)%m for a in A for b in A).values()),sum(not et.r(A,n) for n in range(m)),cubes(A, True))

def layer(A,N,k,s):
    A=set(A)
    T=(N+1).bit_length()-1
    types=defaultdict(set)
    total=good=local=0
    for pos in combinations(range(T),k):
        total+=1
        if any(y-x<=s for x,y in zip(pos,pos[1:])):
            continue
        local+=1
        target=sum(1<<j for j in pos)
        pairs=[(x,target-x) for x in sorted(A) if x<=target-x and target-x in A
               and et.carry_len(x,target-x)<=s]
        if not pairs:
            continue
        good+=1
        x,y=pairs[0]
        def words(v):
            return tuple(((v<<s)>>j)&((2<<s)-1) for j in pos)
        b=(k+1)//2
        w=max((words(x),words(y)),key=lambda a:sum(bool(i) for i in a))
        J=tuple(i for i in range(k) if w[i])[:b]
        assert len(J)==b
        frozen=tuple(pos[i] for i in range(k) if i not in J)
        types[J,w,frozen].add(tuple(pos[i] for i in J))
    largest=max(map(len,types.values()), default=0)
    return (total,local,good,largest)

def smooth(A,N,h):
    # c counts the coefficient of 1_A * 1_[0,h); exact integer energies.
    c=Counter(a+j for a in A for j in range(h))
    return sum(v*(v-1) for v in c.values())

def power_dictionary(A,N):
    A=set(A)
    rows=[]
    for j in range(N.bit_length()):
        n=1<<j
        if n>N: break
        rows.append({Q(a,n) for a in A if a>0 and n-a in A})
    return cheapest(rows)

def cheapest(rows):
    @lru_cache(None)
    def hit(pending):
        if not pending: return ()
        i=min(pending,key=lambda i:len(rows[i]))
        return min(((v,)+hit(tuple(t for t in pending if v not in rows[t]))
                    for v in sorted(rows[i])),key=len)
    return hit(tuple(range(len(rows))))

def reflected_paths(A):
    by_sum={}
    for a in A:
        for b in A:
            by_sum.setdefault(a+b,set()).add(2*a)
    assert all(len(v)%2 == (z%2==0 and z//2 in A) for z,v in by_sum.items())
    peak=max(map(len,by_sum.values()))
    images=[set.union(*(by_sum[x] for x in v)) for v in by_sum.values() if len(v)==peak]
    return sum(a==b for a,b in combinations(images,2)),len(images)*(len(images)-1)//2

def dictionary(A,N):
    # Each output position j ends the block after the preceding output bit.
    # A site has the zero word plus at most one positive word, in absolute bits.
    T=(N+1).bit_length()-1
    jobs=[]
    for pos in combinations(range(T),3):
        n=sum(1<<j for j in pos)
        opts=set()
        for a in A:
            if n-a not in A: continue
            last=-1
            assignment=[]
            for j in pos:
                word=a & ((1<<(j+1))-(1<<(last+1)))
                if word: assignment.append((j,word))
                last=j
            if len(assignment)>=2: opts.add(tuple(assignment))
        jobs.append(opts)
    jobs.sort(key=len)
    best=0
    def fit(i,score,words):
        nonlocal best
        if score+len(jobs)-i<=best: return
        if i==len(jobs):
            best=score
            return
        for opt in jobs[i]:
            if all(words.get(j,w)==w for j,w in opt):
                fit(i+1,score+1,words|dict(opt))
        fit(i+1,score,words)
    fit(0,0,{})
    return best,len(jobs)

def block_rank_bruteforce(F):
    # Independent XOR enumeration. Orient each changing bit interval from the
    # smaller word to the larger word, so their all-small corner is in F.
    best=0
    for a in F:
        def search(corners,low,rank):
            nonlocal best
            best=max(rank,best)
            for b in F:
                move=a^b
                if b<=a or move%(1<<low): continue
                new={x^move for x in corners}
                if new<=F:
                    search(corners|new,move.bit_length(),rank+1)
        search({a},0,0)
    return best

if __name__=='__main__':
    et_tests()
    for name,A,N,K in [*et.hard_instances(),*et.toy_class_examples()]:
        peak=et.rmax(A)
        fibers=[{a for a in A if z-a in A} for z in range(2*max(A)+1) if et.r(A,z)==peak]
        print("peak ranks",N,sorted(Counter(cubes(F,True)[0] for F in fibers).items()))
        print("layer",N,layer(A,N,3,0),layer(A,N,3,1),"Newman h=4",smooth(A,N,4))
    _,A,_,_=list(et.hard_instances())[-1]
    F={a for a in A if 45-a in A}
    print("fiber at 45",sorted(F),cubes(F,True),cubes(F,False))
    A=et.chen_basis(2047)
    V=[0,2,4]; W=[6,8,10]
    assert all((1<<i)+(1<<j) in A for i,j in product(V,W))
    z=sum(1<<i for i in [0,2,6,8])
    print("Chen grid",len(V)*len(W),z,et.r(A,z))

    for _,A,N,_ in [*et.hard_instances(),*et.toy_class_examples()]:
        print("power alphabet",N,[str(v) for v in power_dictionary(A,N)])
        print("reflected",N,reflected_paths(A))
        if N in (45,59): print("dictionary",N,dictionary(A,N))
    for kind,name,X in et.gate_worlds():
        if kind=="weights":
            print("power gate",kind,"support only",power_dictionary(range(len(X)),200))
            continue
        if kind=="Zm":
            m,A=X
            op=lambda a,b:(a+b)%m
            end=m-1
        elif kind=="Z":
            A=X
            op=lambda a,b:a+b
            end=30
        else:
            A=X
            op=lambda a,b:a+2*b
            end=4096
        rows=[]
        for j in range(end.bit_length()):
            n=1<<j
            if n>end: break
            rows.append({Q(v,n) for a in A for b in A if op(a,b)==n
                         for v in (a,2*b if kind=="N_a2b" else b) if v>0})
        bounded=[{v for v in row if v<=1} for row in rows]
        print("power gate",kind,end,"unrestricted words",len(cheapest(rows)),
              "empty rows after <=1",sum(not row for row in bounded))


    for _,A,N,_ in [*et.hard_instances(),*et.toy_class_examples()]:
        assert block_rank_bruteforce(set(A))==cubes(A,True)[0]
    _,A,_,_=list(et.hard_instances())[-1]
    F={a for a in A if 45-a in A}
    assert block_rank_bruteforce(F)==1
    print("block ranks matched (7 sets and fiber at 45)")
