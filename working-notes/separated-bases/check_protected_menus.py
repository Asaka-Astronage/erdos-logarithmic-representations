"""Raw integer carries, forced residue pairs, and ranked upper digits for the sharp menu."""
from collections import Counter,defaultdict
from itertools import combinations_with_replacement,product
from math import ceil,isqrt
from random import Random

rng=Random(70319)
curves=(3,8,-12)
def parents(p):
    return sorted({x+p*((a*x*x-s)%p) for x in range(p) for a in curves
                   for s in range(1+(2*x>=p))})
def unique_data(A,q):
    rows=defaultdict(list)
    for x,y in combinations_with_replacement(A,2):rows[(x+y)%q].append((x,y))
    return rows
def small_lower(p):
    q=p*p;A=parents(p);rows=unique_data(A,q);assert len(rows)==q
    I=range((p+15)//16,3*p//16+1)
    central={2*i+p*(8*(2*i)**2%p) for i in I}
    pairs=[v[0] for v in rows.values() if len(v)==1]
    central_edges=[v for v in pairs if v[0] in central and v[1] in central and v[0]!=v[1]]
    incidence=Counter(x for v in pairs for x in set(v) if x in central)
    # Keep every unique-target endpoint and greedily remove other points preserving coverage.
    def prune(order):
        keep=set(A);counts=Counter({u:len(v) for u,v in rows.items()})
        for a in order:
            removed=Counter((a+b)%q for b in keep)
            if all(counts[n]>k for n,k in removed.items()):
                keep.remove(a);counts.subtract(removed)
        assert all(k>0 for k in counts.values())
        assert all({u,v}<=keep for u,v in pairs)
        assert all(any(counts[(a+b)%q]==1 for b in keep) for a in keep)
        return keep
    r=A[:];rng.shuffle(r);B=prune(A);C=prune(r)
    low=[set(d*x%q for x in A) for d in (1,2,5,-1,-2,-5)]
    ks=[]
    for i,j in ((0,1),(3,2),(3,4),(0,3)):
        z=Counter((x+y)%q for x in low[i] for y in low[j])
        ks.append(max(z.values()))
    assert ks[-1]==len(A)
    degree0=sum(not incidence[z] for z in central)
    print('p,parents,central,total unique,central edges,central with zero unique degree',p,len(A),len(central),len(pairs),len(central_edges),degree0)
    print('two minimal counts,common retained central,all common parents,three legal and one reflected peak',len(B),len(C),len(central&B&C),len(B&C),ks)

def tile(p,H,d):
    q=p*p;low=sorted({d*a%q for a in parents(p)})
    rows=unique_data(low,q);rank={a:i for i,a in enumerate(low)}
    w=H//16;period=max(1,w//16)
    bins=[(H+l*w-w)//2 for l in range(16)]
    # Numerical upper table covering [0.7*w,2*w+1] in a bounded strip for these small w.
    D=set(range(1,2*w+3)); sig=lambda a:rank[a]%period
    S={a+q*(y+k+sig(a)) for a in low for y in D for k in bins}
    count=0
    for n in range(H*q,2*H*q):
        h,r=divmod(n,q);a,b=rows[r][0]
        k=bins[(h-H)//w]
        u=h-2*k-(a+b)//q-sig(a)-sig(b)
        z=u//2
        assert z in D and u-z in D
        a0=a+q*(k+sig(a)+z);b0=b+q*(k+sig(b)+u-z)
        assert a0+b0==n and a0 in S and b0 in S
        count+=1
    maxwin=0;right=0;ss=sorted(S);length=isqrt(H*q)
    for i,a in enumerate(ss):
        while right<len(ss) and ss[right]<a+length:right+=1
        maxwin=max(maxwin,right-i)
    assert min(S)>=.40*H*q and max(S)<=1.2*H*q
    top=[a for a in ss if a>=.7*H*q]
    print('true p,H,d,points,full targets,width,window,top residues',p,H,d,len(ss),count,length,maxwin,len(set(a%q for a in top)))
    return S

def upper_checks():
    # A higher multiplier modulus uses the signed lower carry quotient; all remaining roots are quadratic.
    for p in (43,59,83):
        for d,e in ((1,2),(-1,5),(2,5),(-2,-5)):
            assert all((a*e+b*d)%p for a,b in product(curves,repeat=2))
    for h,j in ((64,1),(128,2),(256,5)):
        tile(7,h,j)
    # Abstract fibre step with unequal occupancies; compare the disjoint-packet bound with actual same-target pairs.
    N=32;t=3;checks=0
    for _ in range(32):
        groups=16;all_pairs=[];buckets=defaultdict(list)
        for z in range(groups):
            left=rng.sample(range(20,32),rng.randrange(4,11));right=rng.sample(range(44,61),rng.randrange(4,11))
            for x,y in zip(left,right):buckets[x+y].append(((0,z,x),(1,z,y)))
        for n,row in buckets.items():
            for i in range(0,len(row)-t+1,t):all_pairs.append((n,row[i:i+t]))
        vs=[v for n,row in all_pairs for pair in row for v in pair]
        total=sum(map(len,buckets.values()))
        assert len(vs)==len(set(vs)) and len(all_pairs)*t>=total-(t-1)*len(buckets);checks+=1
    print('independent reflected upper-fibre packet checks',checks)
if __name__=='__main__':
    for p in (19,31,43,59,83):small_lower(p)
    upper_checks()
