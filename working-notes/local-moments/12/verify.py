"""Independent checks of the round 12 results; standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import json

from verify_transfer import check_transfers


def counts(a,m=None):
    return Counter((i+j)%m if m else i+j for i in a for j in a)


def points(mask,top,root_bit=True):
    if root_bit:
        return {i for i in range(top+1) if mask>>i&1}
    return {0}|{i for i in range(1,top+1) if mask>>(i-1)&1}


def old_duals():
    base=Path(__file__).resolve().parent.parent/'02'
    for k,start,total in [(2,2,-1),(3,1,-366)]:
        data=json.loads((base/f'core_{k}_{start}.json').read_text())
        coef=Counter()
        checked=0
        for s0,terms in data['dual'].items():
            s=int(s0)
            for f,w in terms:coef[tuple(f)]+=w
            for mask in range(1<<s):
                a=points(mask,s,False)
                if int(s>=start)<=sum(s-i in a for i in a)<=k:
                    assert sum(w for f,w in terms if all(i in a for i in f))>=0
                    checked+=1
        assert coef[()]==total and all(v==0 for f,v in coef.items() if f)
        print('original dual',k,start,'sum',total,'valid local atoms',checked)
    # The old cyclic code stores bits 0,...,m-2 for vertices 1,...,m-1.
    d=json.loads((base/'cyclic_14_3_all.json').read_text())
    m=d['m']; laws={}
    for t,l in d['laws'].items():
        for g in d['units']:
            s=g*int(t)%m
            if s in laws:continue
            den=sum(w for a,w in l)
            table=Counter()
            for mask,w in l:
                a={(g*i)%m for i in points(mask,m-1,False)}
                assert 1<=counts(a,m)[s]<=3 and w>0
                for i in a-{0}:table[i,]+=w
                for f in combinations(sorted(a-{0}),2):table[f]+=w
            laws[s]={f:F(w,den) for f,w in table.items()}
    assert len(laws)==14 and all(t==laws[0] for t in laws.values())
    print('cyclic positive control m=14, all rows and',len(laws[0]),'nonzero moments')


def parity_witness():
    # Explicit sets, independent of the search program's signed-literal decoder.
    boxes=((({19,23},{11,17})),(({29,33},{27,37})),(({3,5},set())))
    atoms=[({0,43,47,49}|set().union(*(boxes[i][1-e[i]] for i in range(3))),sum(e)%2)
           for e in product(range(2),repeat=3)]
    anchor=(19,29,5)
    for a,par in atoms:
        assert sum(i in a for i in anchor)%2==par
    laws=[[a for a,p in atoms if p==par] for par in (0,1)]
    def moments(law,s):
        return {(i,j):sum(i in a and j in a for a in law)
                for i in range(1,s+1) for j in range(i,s+1)}
    assert moments(laws[0],50)==moments(laws[1],50)
    tampered=laws[0][:3]+[laws[1][0]]
    assert moments(tampered,50)!=moments(laws[1],50)
    bad=[[],[]]
    for s in range(1,51):
        for par in (0,1):
            if any(not int(s>=48)<=counts(a)[s]<=3 for a in laws[par]):
                bad[par].append(s)
    assert bad==[[42,46,50],[48]]
    for s,par in [(48,0),(50,1)]:
        for a in laws[par]:
            assert s not in a and counts(a)[s]==2 and s//2 not in a
            assert all(F(2,5)<F(i,2)%1<F(3,5) for i in a-{0} if i<=s)
        assert all(counts(a)[s]!=2 for a in laws[1-par])
    assert not any(all(1<=counts(a)[s]<=3 for s in (48,49,50)) for a,p in atoms)
    positive={0,3,19,29,47,49}
    assert all(int(s>=48)<=counts(positive)[s]<=3 for s in range(1,51))
    print('M=48, N=50, phase rows 48 and 50: two parity laws,',len(moments(laws[0],50)),
          'moments; incompatible single-atom supports; free integer positive',sorted(positive))
    # A separate small integer example found by the finite shared LP.
    d=json.loads(Path(__file__).with_name('phase_witness.json').read_text())
    assert len(d['rows'])==d['N']
    full=None
    for s in reversed(range(1,d['N']+1)):
        law=d['rows'][s-1]; den=sum(w for mask,w in law); tm=Counter()
        for mask,w in law:
            a=points(mask,s)
            assert 0 in a and mask<1<<(s+1) and w>0 and int(s>=d['M'])<=counts(a)[s]<=3
            if s in d['targets']:
                assert s not in a and counts(a)[s]==2
                assert any(all(F(2,5)<F(i*u,s)%1<F(3,5) for i in a-{0}) for u in range(s))
            for i in a-{0}:tm[i,]+=F(w,den)
            for f in combinations(sorted(a-{0}),2):tm[f]+=F(w,den)
        if full is None:full=tm
        assert tm=={f:w for f,w in full.items() if max(f)<=s}
    print('finite shared-law control',d['N'],d['M'],d['targets'])


def dilation_checks():
    # Enumerate only distinct coordinates appearing in the terminal collision and implication tree.
    graphs={7:([(1,3),(3,9),(1,7)],(1,9,3,7)),
            5:([(1,3),(3,9),(9,27),(1,5),(5,25)],(1,27,3,25))}
    checked=0
    for t,(arcs,(a,b,c,d)) in graphs.items():
        vertices=sorted({i for e in arcs for i in e})
        assert a+b==c+d and len({a,b,c,d})==4
        for bits in product(range(2),repeat=len(vertices)):
            x=dict(zip(vertices,bits))
            selected={i for i,v in x.items() if v}
            if counts(selected|{0})[a+b]<=3:
                assert x[1]<=sum(x[i]*(1-x[j]) for i,j in arcs)
            checked+=1
    # Check the transfer step on full local rows for short odd targets.
    for s in (3,5,7,9,15):
        for m in range(1<<s):
            a=points(m,s,False); r=sum(s-i in a for i in a)
            if 1<=r<=3:
                t=sum(s-i in a for i in a if 0<i<s-i)
                assert (s in a)+t==1
                for k in a:
                    assert int(s not in a)==t
    for M in range(1,2001):
        L=128*(M+1); d=(M-1)//3
        assert 9*(2*d+1)*(2*L+1)<(49*(M+1))**2
        assert (L-M)//2>63*(M+1)
    # Positive control for the one-generator obstruction.
    powers={0}|{3**i for i in range(14)}
    assert max(Counter(i+j for i in powers for j in powers if i<=j).values())==1
    print('two dilation trees,',checked,'bit assignments; odd-row transfer; M=1..2000 bounds; ternary control')


def cyclic_checks():
    valid=pair_checks=global_cases=0
    for m in (2,4,6,8,10,12,14):
        h=m//2
        for mask in range(1,1<<m,2):
            a=points(mask,m-1); v=len(a)
            r=counts(a,m)
            u=Counter((i+j)%m for i in a for j in a if i<=j)
            P=sum((-1)**i for i in a)
            D=sum((i+h)%m not in a for i in a)
            assert P**2==2*sum((-1)**s*u[s] for s in range(m))-v
            lhs=rhs=0
            for i in a:
                for j in a:
                    if j in (i,(i+h)%m):continue
                    cost=int((i+h)%m not in a)+int((j+h)%m not in a)
                    lhs+=1;rhs+=cost
                    if r[(i+j)%m]<=3:
                        assert cost>=1
                        pair_checks+=1
            assert lhs==v*v-2*v+D and rhs==2*(v-1)*D
            for s in range(m):
                if r[s]<=3:
                    diag=int(not s%2 and s//2 in a and s//2+h in a)
                    assert u[s]==1-int(r[s]==0)+int(r[s]==3)+diag
                    valid+=1
            if max(r.values())<=3:
                holes={s for s in range(m) if r[s]==0}
                cap={s for s in range(m) if r[s]==3}
                odd=sum(s%2 for s in holes); even=len(holes)-odd
                assert v*(P**2+D)==2*v*(len(cap)+odd-even)
                z=odd+len(cap)
                assert (4*z+2)*(4*z+3)>=2*(m-len(holes))
                global_cases+=1
    assert [counts({0,1,2},4)[s] for s in range(4)]==[2,2,3,2]
    print('even cyclic: local rows',valid,'antipodal inequalities',pair_checks,
          'global integer controls',global_cases,'m=4 saturation at 2')


if __name__=='__main__':
    old_duals()
    parity_witness()
    check_transfers()
    dilation_checks()
    cyclic_checks()
