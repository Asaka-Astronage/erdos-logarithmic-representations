"""Independent integer and rational checks. Run with python3 -B verify.py."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd
from pathlib import Path
import json
import os
import subprocess
import tempfile

from verify_transfer import check_transfer

ROOT = Path(__file__).resolve().parent


def ordered(points, modulus=None):
    return Counter((a+b) % modulus if modulus else a+b for a in points for b in points)


def coordinate_moments(law):
    sums = Counter()
    for a,w in law:
        for d in (1,2):
            for coords in combinations(sorted(a-{0}),d):
                sums[coords] += w
    return sums


def terminal_examples():
    # The supplied discoveries store distributions row by row; count actual pairs.
    for path in sorted(ROOT.glob('phase[0-9]*.json')):
        data = json.loads(path.read_text())
        n, start, anchor = data['N'], data['M'], data['anchor']
        values = []
        for s, raw in enumerate(data['rows'],1):
            den = sum(w for _,w in raw)
            law = []
            for mask,w in raw:
                a = {i for i in range(s+1) if mask >> i & 1}
                assert mask < 1 << (s+1) and 0 in a and w>0
                r = ordered(a)[s]
                assert int(s>=start)<=r<=3
                if s==n:
                    assert (n in a)==bool(anchor) and r==2
                    assert any(all(F(2,5)<(F((2*u+anchor)*i,2*n)%1)<F(3,5)
                                   for i in a-{0}) for u in range(n))
                law.append((a,F(w,den)))
            values.append(coordinate_moments(law))
        assert len(values)==n
        for s,table in enumerate(values,1):
            assert table=={ij:v for ij,v in values[-1].items() if max(ij)<=s}
        # A different enumeration for minimal start among actual integer grid examples.
        best = n+1
        for u in range(n):
            eligible = [i for i in range(1,n) if F(2,5)<F(i*(2*u+anchor),2*n)%1<F(3,5)]
            core = {0,n} if anchor else {0}
            for d in range(len(eligible)+1):
                for subset in combinations(eligible,d):
                    a=core|set(subset)
                    r=ordered(a)
                    if r[n]==2 and all(r[s]<=3 for s in range(1,n+1)):
                        best=min(best,1+max((s for s in range(1,n+1) if r[s]==0),default=0))
        assert best==data['integer_start']
        print('terminal',n,'anchor',anchor,'integer-grid first start',best,'rational rows OK')


def weighted_terminal():
    # Random phase and two different normalizing sums T. The winner is uniform
    # within each phase. The law on the losing endpoints is constructed by counts.
    n=84
    law = Counter()
    baseline = Counter()
    expected_win = Counter()
    for u,t,p,qlaw in [(1,4,F(1,2),{0:F(1,3),3:F(2,3)}),
                        (3,6,F(1,3),{0:F(1,3),2:F(4,9),5:F(2,9)})]:
        eligible=[i for i in range(1,n//2) if F(2,5)<F(i*u,n)%1<F(3,5)]
        mirrors=[(i,n-i) for i in eligible[:t]]
        assert len(mirrors)==t
        vertices = sorted(i for e in mirrors for i in e)
        for i in vertices:baseline[(i,)]+=p/2
        for i,j in combinations(vertices,2):
            if i+j==n: expected_win[(i,j)]+=F(1,2*t)
            else: baseline[(i,j)]+=p*p/2
        for winner in range(t):
            for size,probability in qlaw.items():
                for indices in combinations([i for i in range(t) if i!=winner],size):
                    for sides in product((0,1),repeat=size):
                        atom = frozenset((0,*mirrors[winner],*(mirrors[i][s] for i,s in zip(indices,sides))))
                        weight=probability/(2*t*comb(t-1,size)*2**size)
                        assert ordered(atom)[n]==2
                        assert all(F(2,5)<F(x*u,n)%1<F(3,5) for x in atom-{0})
                        law[atom]+=weight
    actual=coordinate_moments(law.items())
    assert sum(law.values())==1 and actual==baseline+expected_win
    assert sum(expected_win.values())==1
    tampered=law.copy()
    a=next(iter(law))
    tampered[a]+=F(1,1000)
    b=next(k for k in law if k!=a)
    tampered[b]-=F(1,1000)
    assert coordinate_moments(tampered.items())!=actual
    print('phase-conditioned terminal N=84, branches T=1,2/3,',len(law),'atoms;',
          len(actual),'nonzero shared entries verified, perturbation detected')


def phase_geometry():
    # Independent direct circle distances for all grid orders in the stated range.
    for q in range(2,301):
        for shift in ([0,1] if q%2 else [0]):
            near = [min(2*u+shift,2*q-2*u-shift) for u in range(q)]
            assert 3*min(near)<=q  # distance <= 1/6
    # b and a-b need not be units. Compare affine solution lists to direct pairing.
    for n in (45,63,70,84,91,105,125):
        co=[i for i in range(-3,4) if i]
        groups=Counter()
        for a,b in product(co,repeat=2):
            for c in (-1,0,1):
                if a==b:continue
                actual=Counter()
                for i in range(1,n):
                    partners=[j for j in range(1,n) if j!=i and (a*i+b*j+c)%n==0]
                    assert len(partners)<=gcd(b,n)
                    actual.update((i+j)%n for j in partners)
                assert max(actual.values(),default=0)<=gcd(a-b,n)
                groups.update(actual)
        print('affine lattice',n,'max off-equal-frequency incidences per residue',max(groups.values()))
    # Check the moving-index implications at the level of each Boolean atom.
    for mask in range(256):
        a = {0}|{i+1 for i in range(8) if mask>>i&1}
        positive=a-{0}
        pairs=Counter(x+y for x,y in combinations(positive,2))
        event = any(all(x in a for x in term) and pairs[sum(term)] for term in ((1,1,1),(1,1,3),(1,3,3)))
        if ordered(a)[8]<=3:
            assert int(1 in a)<=sum(1 in a and s not in a for s in (3,5,7))
        if 1 in a and pairs[3]:assert event
        if 1 in a and 3 in a and (pairs[5] or pairs[7]):assert event
    print('moving-point relations: all 256 atoms, with the row-8 upper bound checked separately')


def cyclic_examples(tmp):
    exe=tmp/'check'
    env={**os.environ,'TMPDIR':str(tmp)}
    subprocess.run(['c++','-std=c++17','-O3',str(ROOT/'verify_support.cpp'),'-o',str(exe)],env=env,check=True)
    for m in (91,105):
        data=json.loads((ROOT/f'cut{m}.json').read_text())
        units=[g for g in range(1,m) if gcd(g,m)==1]
        output=subprocess.check_output([str(exe),str(m)],text=True)
        normalized={tuple(sorted(map(int,row.split()))) for row in output.splitlines()}
        shapes={min(tuple(sorted(g*i%m for i in a)) for g in units) for a in normalized}
        assert len(shapes)==data['orbits']
        assert normalized=={tuple(sorted(map(int,row.split()))) for row in
                            (ROOT/f'candidates{m}.txt').read_text().splitlines()}
        vals=[]; full=0
        for a in shapes:
            assert len(a)*(len(a)+1)//2==m
            r=ordered(a,m)
            diag=Counter(2*i%m for i in a)
            assert all((r[s]+diag[s])%2==0 for s in range(m))
            u=[(r[s]+diag[s])//2 for s in range(m)]
            score=sum(w*(u[g*s%m]-1) for s,j,w in data['terms'] for g in units if g*j%m in a)
            vals.append(score)
            full+=len({tuple(sorted(g*i%m for i in a)) for g in units})
        assert (min(vals),max(vals))==(data['lower'],data['upper'])
        assert min(vals)>0 and min(-v for v in vals)<0
        print('cyclic',m,'normalized',len(normalized),'all rooted supports',full,'orbits',len(vals),
              'terms',len(data['terms']),'min/max',min(vals),max(vals),'sign reversal rejected')


def cyclic_bounds():
    # Check the nonnegative local-polynomial proof on whole small cubes.
    count=0
    for m in (3,5,7,9,11):
        for mask in range(1,1<<m,2):
            a={i for i in range(m) if mask>>i&1}
            v=len(a)
            r=ordered(a,m)
            delta=[]
            for s in range(m):
                h=int((s*pow(2,-1,m))%m in a)
                d=r[s]-2  # 2 U_s - 2 - x_h
                delta.append(d)
                if 1<=r[s]<=3:
                    assert abs(d)==h
                    for k in range(1,6):
                        y=2*(v-k)-1
                        assert 2*y*d<=h*(y*y+1)
                    count+=1
            assert sum(delta)==v*v-2*m
    for a in ({0,1},{0,1,2}):
        r=ordered(a,3)
        assert all(1<=r[s]<=3 for s in range(3))
        assert all((r[s]+int((2*s)%3 in a))//2==1 if len(a)==2 else
                   (r[s]-int((2*s)%3 in a))//2==1 for s in range(3))
    print('cyclic size inequality:',count,'admissible atom-targets; both equality sizes at m=3')
    # Direct integer positive control for K=3 with seven residue classes.
    assert [ordered({0,1,2,4},7)[s] for s in range(7)]==[1,3,3,2,3,2,2]


if __name__=='__main__':
    terminal_examples()
    weighted_terminal()
    phase_geometry()
    check_transfer()
    cyclic_bounds()
    with tempfile.TemporaryDirectory(dir=ROOT) as d:
        cyclic_examples(Path(d))
    print('all checks passed')
