"""Direct ordered residue sums and integer moment checks; no LP dependencies."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import gzip, json

M=19
P=range(1,M)

def counts(A):
    return Counter((a+b)%M for a in A for b in A)

def bits(A):
    return sum(1<<i for i in A)

def move(c,g):
    return tuple(sorted(i*g%M for i in c))

def setup():
    forbidden={}
    for edge in combinations(P,2):
        r=counts((0,*edge))
        for s in range(M):
            if r[s]>2:
                forbidden[edge]=s
                break
    coordinates=[(i,) for i in P]+[c for c in combinations(P,2) if c not in forbidden]
    return forbidden,coordinates

def orbit_edges(starts):
    return {tuple(sorted((a,4*a%M))) for a in starts}

def exact_laws(name,expected):
    forbidden,coords=setup()
    with gzip.open(name+'_exact.json.gz','rt') as f: data=json.load(f)
    shared={c:Fraction(v) for c,v in zip([(),*coords],data['moments'],strict=True)}
    shared.update({c:Fraction(0) for c in forbidden})
    assert shared[()]==1
    group=data['group']
    seen=set(); covered=set(); natoms=0; wrap=None
    for targets,law in data['laws']:
        for g in group:
            row=move(targets,g)
            seen.add(row)
            tally=Counter()
            den=0
            for mask,w in law:
                assert isinstance(w,int) and w>0 and 0<mask<1<<19 and mask&1
                A=sorted((i*g)%19 for i in range(19) if mask>>i&1)
                r=counts(A)
                assert r[0]==1 and all(1<=r[s]<=2 for s in row)
                if 1 in row and 1 not in A and wrap is None:
                    wrap=A
                den+=w
                for i in A[1:]: tally[i,]+=w
                for c in combinations(A[1:],2): tally[c]+=w
            assert den>0
            for c,v in shared.items():
                if c: assert tally[c]*v.denominator==den*v.numerator
            covered.update(row)
            natoms+=len(law)
    assert {r for r in seen if len(r)==2}==expected and covered==set(P)
    print(name,'pairs',len(expected),'expanded atoms',natoms,'wrap at 1',wrap)
    return data

def integer_cut():
    forbidden,coords=setup()
    fm=[bits(pair) for pair in forbidden]
    legal=[]
    for raw in range(1,1<<19,2):
        if any(mask&raw==mask for mask in fm):continue
        A=[i for i in range(19) if raw>>i&1]
        legal.append((raw,counts(A)))
    data=json.loads(Path('order3_cut.json').read_text())
    total=Counter()
    checked=0;rows=set()
    for t,k,co in data['laws']:
        terms=[(coords[i-1],v) for i,v in co]
        for g in data['group']:
            row=move(t,g)
            rows.add(row)
            terms_g=[(move(c,g),v) for c,v in terms]
            vals=[(bits(c),v) for c,v in terms_g]
            evaluations=[k+sum(v for b,v in vals if w&b==b)
                         for w,r in legal if all(1<=r[s]<=2 for s in row)]
            assert min(evaluations)==0
            checked+=len(evaluations)
            total[()]+=k
            for c,v in terms_g:total[c]+=v
            # The L*B penalty restores the polynomial when a forbidden pair is present.
            bound=abs(k)+sum(abs(v) for c,v in terms_g)
            for c in forbidden:
                total[c]+=bound
                # The supplier subtracts the same term. Its monomial vanishes there.
                assert counts((0,*c))[forbidden[c]]>2
                total[c]-=bound
    good=set(combinations(P,2))-orbit_edges(P)
    assert rows==good|orbit_edges([1,7,11])
    assert total.pop(())==-1956 and not any(total.values())
    print('order-three cut:',len(legal),'reduced sets,',checked,'accepted row/atom pairs, constant -1956.')
    return good

def verify():
    good=integer_cut()
    exact_laws('good2',good|orbit_edges([1,18]))
    exact_laws('two_of_three',good|orbit_edges([1,7]))
    exact_laws('coset12',orbit_edges([g*t%19 for g in [pow(2,3*j,19) for j in range(6)] for t in [1,2]]))
    assert Counter((a+b)%3 for a in (0,1) for b in (0,1))=={0:1,1:2,2:1}

if __name__=='__main__':verify()
