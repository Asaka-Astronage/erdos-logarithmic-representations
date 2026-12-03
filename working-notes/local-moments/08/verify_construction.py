"""Exact finite checks for the mask, the arithmetic construction and the cyclic cases."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod


def mask_checks():
    # Compute the joint moments by summing integer weights over all initial
    # marked sets. Recover *all* final atom probabilities by Möbius inversion.
    graphs=[
        (4,[(0,1),(1,2),(2,3)]),
        (5,[(0,1),(1,2),(2,3),(3,4),(4,0)]),
        (5,[(0,j) for j in range(1,5)]),
        (6,[(0,1),(1,2),(2,3),(3,4),(4,5)]),
    ]
    cases=altered=0
    for n,edges in graphs:
        neighbors=[{j for j in range(n) if (i,j) in edges or (j,i) in edges} for i in range(n)]
        delta=2+max(map(len,neighbors))
        den=4096*delta**12
        h=1-Fraction(1,8*delta**4)
        mcount=1<<n
        forbidden=[sum(1<<i for i in c) for c in combinations(range(n),3)
                   if sum(len(neighbors[i].intersection(c)) for i in c)>=4]
        candidate=Counter()
        for chosen in range(mcount):
            survivors=chosen
            for triple in forbidden:
                if chosen&triple==triple:
                    survivors &= ~triple
            candidate[survivors]+=(den-1)**(n-chosen.bit_count())
        def moment(s):
            return Fraction(sum(v for mask,v in candidate.items() if mask&s==s),den**n)
        probs={s:moment(s) for s in range(mcount)}
        for i in range(n):
            near={i}
            for _ in range(4):
                near.update(set().union(*(neighbors[j] for j in near)))
            for j in range(i+1,n):
                bits=(1<<i)|(1<<j)
                raw=moment(bits)
                ratio=moment(1<<i)*moment(1<<j)/raw
                if j not in near:
                    assert ratio==1
                    continue
                joint=h*h*ratio
                assert 2*h-1<=joint<=h
                altered+=int(ratio!=1)
                for s in probs:
                    if s&bits==bits:
                        probs[s]*=joint
                    elif s&bits:
                        probs[s]*=h
        law=dict(probs)
        for i in range(n):
            for s in range(mcount):
                if not s>>i&1:
                    law[s]-=law[s|(1<<i)]
        assert sum(law.values())==1 and min(law.values())>=0
        for s,weight in law.items():
            if weight:
                assert all(s&t!=t for t in forbidden)
        def observed(s):
            return sum(v for key,v in law.items() if key&s==s)
        for i,j in combinations(range(n),2):
            assert observed((1<<i)|(1<<j))==observed(1<<i)*observed(1<<j)
            cases+=1
    assert altered
    print('mask: exact Boolean laws, pairs, raw pairs needing correction:',len(graphs),cases,altered)


def seed_checks():
    # Greedy bit forms from the proof, exhaustive checks on a small prefix.
    k=4
    vec=[]
    for t in range(1,25):
        forbidden={0}
        for d in range(1,k):
            for subset in combinations(vec,d):
                s=0
                for u in subset: s^=u
                forbidden.add(s)
        v=next(i for i in range(len(forbidden)+1) if i not in forbidden)
        assert v.bit_length()<=1+k*(2*t).bit_length()
        vec.append(v)
    checked=0
    for four in combinations(vec,4):
        # enumerate the span, verifying joint uniformity by rank
        span={0}
        for v in four: span|={s^v for s in span}
        assert len(span)==16
        checked+=1
    print('limited independence: verified every 4-column rank in a 24-column prefix:',checked)


def arithmetic_checks():
    # Generate the digit set by *testing* base-4 digits, independently of
    # the enumeration in the proof. Check every midpoint, including endpoints
    # outside the counting interval up to twice the midpoint.
    def binary_digits_in_base4(n):
        while n:
            n,d=divmod(n,4)
            if d>=2: return False
        return True
    limit=100000
    for gap,period,offsets,num,den in [
        (False,24,[1,4,7,10],2,4),
        (True,156,[1+3*(i+j) for i in (0,1,2,4,8) for j in (0,17)],6,10)
    ]:
        A={0}|{x for x in range(1,2*limit+1) if x%period in offsets and binary_digits_in_base4(x//period)}
        mids=Counter()
        a=sorted(A)
        for i,x in enumerate(a):
            for y in a[i+1:]:
                if x+y>2*limit: break
                if x>0: assert x+y not in A
                if (x+y)%2==0 and (x+y)//2 in A:
                    mids[(x+y)//2]+=1
        expected=([4,7] if not gap else [1+3*(i+j) for i in (1,2,4) for j in (0,17)])
        assert all(mids[u]==int(u>0 and u%period in expected) for u in A if u<=limit)
        assert Fraction(len(expected),len(offsets))==Fraction(num,den)
        print('AP model: period, counted points with root, midpoint triples, limiting ratio:',
              period,sum(u<=limit for u in A),sum(mids.values()),Fraction(num,den))


def verify_cyclic_branches():
    # For every target and for all possible exceptional atoms with at most
    # two positive points, calculate both the collision condition and the
    # first-moment budget directly, in even and odd groups with rational p.
    count=0
    for m in (26,27,42,43):
        p=Fraction(1,4 if m<=27 else 5)
        for s in range(m):
            diagonal=[i for i in range(m) if 2*i%m==s]
            edges=[(i,j) for i,j in combinations(range(m),2) if (i+j)%m==s]
            edge_mass=sum(p if i==0 else p*p for i,j in edges)
            if m%2==0:
                double_mass=prod(1 if i==0 else p for i in diagonal) if len(diagonal)==2 else 0
                assert edge_mass==1-double_mass
            elif s:
                assert edge_mass==1
            else:
                assert edge_mass<=1
            for k in (0,1,2):
                for tup in combinations(range(1,m),k):
                    A={0,*tup}
                    D=sum(i in A and j in A for i,j in edges)
                    H=sum(i in A for i in diagonal)
                    assert D<=1 and not (D and H==2)
                    if m%2==0 or s:
                        W=1-D-int(H==2)
                        assert W in (0,1) and 1<=2*D+2*W+H<=3
                    count+=1
    print('cyclic completion: exceptional atom/target checks, odd and even:',count)


def verify():
    mask_checks()
    seed_checks()
    arithmetic_checks()
    verify_cyclic_branches()
