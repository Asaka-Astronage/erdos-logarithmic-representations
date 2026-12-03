"""Read the finite witnesses without the search programs, NumPy, or a solver."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, isqrt
from pathlib import Path
import json
from verify_phase import run as check_phase
from residue_support import enumerate_shapes

def verify_cycle(m, mutate=False):
    book=json.loads(Path(f'cycle{m}.json').read_text())
    assert m==book['m']
    table={}
    units=[u for u in range(1,m) if gcd(u,m)==1]
    records=0
    wrap=None
    for s in range(m):
        base=gcd(s,m) if s else 1
        g=next(u for u in units if not s or base*u%m==s)
        law=book['laws'][str(base)]
        moments=Counter()
        for k,(mask,w) in enumerate(law):
            assert mask>0 and mask<1<<m and mask&1 and type(w) is int and w>0
            if mutate and s==2 and not k:w+=1
            points=sorted(i*g%m for i in range(m) if mask>>i&1)
            total=sum((i+j)%m==s for i in points for j in points)
            assert 1<=total<=2
            if s and wrap is None and not any(i+j==s for i in points for j in points):
                wrap=(s,points,total)
            moments[()]+=w
            for j in points[1:]:moments[j,]+=w
            for pair in combinations(points[1:],2):moments[pair]+=w
            records+=1
        z=moments.pop(())
        if not s:
            table=dict(moments)
            den=z
        else:
            assert moments.keys()==table.keys()
            assert all(w*den==z*table[c] for c,w in moments.items()),'shared moments'
    if not mutate:
        assert wrap
        singles={Fraction(w,den) for c,w in table.items() if len(c)==1}
        pairs={Fraction(w,den) for c,w in table.items() if len(c)==2}
        print('cyclic',m,'rows',m,'transported atoms (with multiplicity)',records,
              'coordinates per row',m*(m-1)//2,'positive distinct singleton/pair values',len(singles),len(pairs))
        print('  modular-only representation control',wrap)

def legal_shape(a,m):
    sums=Counter((i+j)%m for i,j in combinations(a,2))
    # All midpoint collisions forbidden, and all nonroot sums from distinct
    # positive endpoints must avoid selected nonzero points.
    if any(sums[2*b%m] for b in a):return False
    return all(not ((i+j)%m in a and (i+j)%m) for i,j in combinations(a[1:],2))

def verify_cardinality():
    for m,k in [(15,5),(21,6)]:
        survivors=[sum(legal_shape((0,)+p,m) for p in combinations(range(1,m),n-1)) for n in range(1,k+1)]
        assert survivors==({15:[1,14,72,56,0],21:[1,20,162,424,154,0]}[m])
        print('triangular',m,'allowed rooted sets by sizes 1..k:',survivors)
    candidate=(0,1,3,11,17,25,27,32,41)
    assert legal_shape(candidate,45) and comb(len(candidate)+1,2)==45
    print('triangular 45 scalar and support tests pass for',candidate)
    counts55=Counter(len(a) for a in enumerate_shapes(55,10))
    assert counts55==dict(enumerate([1,54,1350,18200,124730,372940,393000,111460,6690],1))
    print('triangular 55 sizes 1..10:',[counts55[n] for n in range(1,11)])
    # Separate enumeration for 45 directly forbids pair-mask completions when a
    # largest element is added. Discovery used descending modular neighbor removal.
    m=45
    banned=set()
    for i in range(m):
        for j in range(i+1,m):
            banned.add(frozenset((i,j,((i+j)*23)%m))-{0})
            if i and (i+j)%m:
                banned.add(frozenset((i,j,(i+j)%m)))
    exclude=[[] for _ in range(m)]
    for f in banned:
        end=max(f)
        exclude[end].append(sum(1<<i for i in f if i<end))
    def sweep(start,tail):
        if len(tail)==8:
            yield (0,)+tail
            return
        mask=sum(1<<i for i in tail)
        for v in range(start,m-7+len(tail)):
            if all(mask&f!=f for f in exclude[v]):
                yield from sweep(v+1,tail+(v,))
    aa=list(sweep(1,()))
    assert len(aa)==24
    for a in aa:
        assert legal_shape(a,45)
        u=Counter((i+j)%45 for i in a for j in a if i<=j)
        assert u[15]+u[30]==1
    print('triangular 45: all 24 candidate sets have U(15)+U(30)=1')
    for m in range(1,251,2):
        k=(isqrt(8*m+1)-1)//2
        if comb(k+1,2)==m:continue
        delta=min(m-comb(k+1,2),comb(k+2,2)-m)
        assert min((2*v-2*k-1)*(comb(v+1,2)-m) for v in range(m+1))==delta>0
    for m in [3,5,7,9]:
        for mask in range(1,1<<m,2):
            a=[i for i in range(m) if mask>>i&1]
            u=Counter((i+j)%m for i in a for j in a if i<=j)
            n=len(a)
            for shift in (2,3,4):
                assert sum((n-shift)*(u[s]-1) for s in range(m))==(n-shift)*(comb(n+1,2)-m)
    a={0,1}
    assert [sum((i+j)%3==s for i in a for j in a) for s in range(3)]==[1,2,1]
    print('integer cardinality gap verified for all nontriangular odd m <= 249; positive control m=3, r=(1,2,1)')

if __name__=='__main__':
    check_phase()
    verify_cardinality()
    for m in (25,27):verify_cycle(m)
    try:verify_cycle(25,mutate=True)
    except AssertionError as error:
        assert str(error)=='shared moments'
        print('one changed positive weight rejected by coordinate comparisons')
    else:raise AssertionError('negative control passed')
