"""Verify the finite claims by integer counting, without the search modules."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
PREVIOUS = ROOT.parent
R2 = PREVIOUS / '02'
R13 = PREVIOUS / '13'


def read(path):
    return json.loads(path.read_text())


def counts(points, modulus=None):
    if modulus:
        return Counter((a+b) % modulus for a in points for b in points)
    return Counter(a+b for a in points for b in points)


def cyclic_moments(law, t, g, rotate=True):
    totals = Counter()
    denominator = 0
    for mask, weight in law:
        assert type(mask) is type(weight) is int and weight > 0 and 0 < mask < 2**19 and mask & 1
        points = {i*g % 19 for i in range(19) if mask >> i & 1}
        if not rotate:
            points = {i for i in range(19) if mask >> i & 1}
        r = counts(points, 19)
        assert r[0] == 1 and 1 <= r[g] <= 2 and 1 <= r[g*t % 19] <= 2
        for i in points - {0}:
            totals[i, i] += weight
        for e in combinations(sorted(points - {0}), 2):
            totals[e] += weight
        denominator += weight
    assert denominator > 0
    return totals, denominator


def verify_cycle():
    laws = read(ROOT / 'joint19.json')
    assert sorted(map(int, laws)) == [2, 3, 6, 7, 8, 9, 14, 18]
    common = {}
    covered = set()
    atom_count = 0
    for key, law in laws.items():
        t = int(key)
        for g in range(1, 19):
            numer, den = cyclic_moments(law, t, g)
            moments = {(i, j): F(numer[i, j], den) for i in range(1, 19) for j in range(i, 19)}
            if not common:
                common = moments
            assert common == moments
            covered.add(tuple(sorted((g, g*t % 19))))
            atom_count += len(law)
    advertised = (62, 0, 17, 21, 21, 15, 18, 11, 23, 0, 18, 11, 17, 11, 11, 15, 23, 0)
    assert all(common[1,j]*240 == value for j, value in enumerate(advertised, 1))
    all_pairs = set(combinations(range(1, 19), 2))
    bad = {tuple(sorted((g, 4*g % 19))) for g in range(1, 19)}
    assert covered == all_pairs - bad and len(covered) == 135
    print(f'Z/19: all {len(common)} positive-coordinate moments agree across 144 unit-image laws, '
          f'{atom_count} atoms with multiplicity, 135 nonzero target pairs + 18 pairs with zero.')
    # The old exceptional orbit: generate every rooted subset from scratch.
    cut = read(R13 / 'cycle19.json')['4']
    forbid = {e for e in all_pairs if max(counts({0, *e}, 19).values()) > 2}
    terms = [(frozenset(a), frozenset(b), w) for a, b, w in cut['terms']]
    assert all(len(a) == len(b) and len(a) in (1, 2) and isinstance(w,int) for a,b,w in terms)
    assert all(any({g*i % 19 for i in a} == b for g in range(1,19)) for a,b,w in terms)
    forbid_bits = [sum(1 << (i-1) for i in e) for e in forbid]
    feasible = []
    for word in range(2**18):
        if any(word & mask == mask for mask in forbid_bits):
            continue
        points = {0, *(i for i in range(1, 19) if word >> (i-1) & 1)}
        r = counts(points, 19)
        if 1 <= r[1] <= 2 and 1 <= r[4] <= 2:
            feasible.append(sum(w*(int(a<=points) - int(b<=points)) for a,b,w in terms))
    assert min(feasible) == cut['margin'] == 4
    print(f'Z/19: exceptional ratio 4, {len(feasible)} legal reduced atoms, minimum 4, '
          'averaged integer constant -72.')
    wrong = [entry.copy() for entry in laws['2']]
    wrong[0][1] += 1
    numer, den = cyclic_moments(wrong, 2, 1)
    assert any(F(numer[e], den) != value for e,value in common.items())
    print('Z/19: changing one positive weight by 1 breaks the common marginals.')


def critical_angles(n):
    edges = {F(0), F(1)}
    for i in range(1, n+1):
        for u in range(i):
            edges.update((F(5*u+2,5*i), F(5*u+3,5*i)))
    order = sorted(edges)
    return order + [(a+b)/2 for a,b in zip(order,order[1:])]


def verify_phase():
    ex = read(ROOT / 'phase_example.json')
    n, start, targets = ex['N'], ex['M'], ex['S']
    assert (start, n, targets) == (19, 23, [21,23])
    p = Counter()
    for coords, angle in ex['atoms']:
        points = {0, *coords}
        r = counts(points)
        assert max(r.values()) <= 3 and all(r[s] > 0 for s in range(start,n+1))
        for s in targets:
            assert r[s] == 2 and s not in points and (s%2 or s//2 not in points)
        a,b = angle
        assert all(2*b < 5*(i*a % b) < 3*b for i in coords)
        for i in coords:
            p[i] += F(1, len(ex['atoms']))
        for i in range(n+1):
            for j in range(i,n+1):
                assert sum(i<=v<=j for v in points) <= isqrt(3*(2*(j-i+1)-1))
    cells=critical_angles(n)
    outside=min(sum(v for i,v in p.items() if not F(2,5) < (i*x)%1 < F(3,5))
                for x in cells)
    assert outside == F(3,2)
    print(f'Joint phase: [19,23], targets 21 and 23, all ordered sums and interval cuts pass. '
          f'{len(cells)} endpoint/interior angles, minimum expected points outside = {outside}.')
    # Verify the algebraic obstruction independently at every combinatorial angle
    # for the normalized seed j theta, including boundary angles.
    tested = 0
    for q in range(2,11):
        for x in critical_angles(2*q+1):
            inside=lambda t: F(2,5)<(t*x)%1<F(3,5)
            if not inside(1):
                continue
            for i in range(3,2*q+2,2):
                assert F(1,5) <= (i*x)%1 <= F(4,5)
                if not inside(i):
                    break
            else:
                odds=set(range(3,2*q+2,2))
                assert counts(odds)[2*q+4] == q
            tested+=1
    print(f'Fixed angle: {tested} endpoint/interior seed cases for q=2,...,10 agree with '
          'the odd-multiple implication and the ordered count.')


def old_points(mask, n):
    assert isinstance(mask,int) and 0<=mask<2**n
    return {0, *(i for i in range(1,n+1) if mask >> (i-1) & 1)}


def old_law(rows, targets, coords, k, start, entries=None):
    assert set(map(int,rows)) == set(targets)
    common={}
    for n in targets:
        local=[c for c in coords if max(c)<=n and (entries is None or (n,c) in entries)]
        values=Counter()
        den=0
        for mask,weight in rows[str(n)]:
            assert isinstance(weight,int) and weight>0
            points=old_points(mask,n)
            assert int(n>=start)<=sum(n-i in points for i in points)<=k
            den+=weight
            for c in local:
                if all(i in points for i in c):
                    values[c]+=weight
        assert den>0
        for c in local:
            v=F(values[c],den)
            assert common.setdefault(c,v)==v


def verify_old(k, start):
    core=read(R2/f'core_{k}_{start}.json')
    inc=read(R2/f'incidences_{k}_{start}.json')
    coords=list(map(tuple,core['moments']))
    n=core['N']
    targets=core['targets']
    for doc in [core,inc]:
        co=Counter()
        incidence=set()
        for key,terms in doc['dual'].items():
            t=int(key)
            for c,v in terms:
                assert type(v) is int and (not c or tuple(c) in coords and max(c)<=t)
                co[tuple(c)]+=v
                if c and v:
                    incidence.add((t,tuple(c)))
            for word in range(1<<t):
                points=old_points(word,t)
                if int(t>=start)<=sum(t-i in points for i in points)<=k:
                    assert sum(v for c,v in terms if all(i in points for i in c))>=0
        constant = -1 if k==2 else (-366 if doc is core else -48)
        assert co.pop(()) == constant and not any(co.values())
        seen=set()
        for d in doc['deletions']:
            if 'target' in d:
                tag=d['target']
                old_law(d['laws'],[s for s in targets if s!=tag],coords,k,start)
            elif 'moment' in d:
                tag=tuple(d['moment'])
                old_law(d['laws'],targets,[c for c in coords if c!=tag],k,start)
            else:
                tag=(d['n'],tuple(d['c']))
                old_law(d['laws'],targets,coords,k,start,incidence-{tag})
            assert tag not in seen
            seen.add(tag)
        assert seen == (set(targets)|set(coords) if doc is core else incidence)
    old_law(read(R2/f'plain_{k}_{start}.json'),range(1,n+1),[(i,) for i in range(1,n+1)],k,start)
    print(f'Original ({k},{start},{n}): integer dual and {len(targets)+len(coords)} '
          f'target/monomial deletions, {len(incidence)} single-equation deletions, '
          'full singleton controls pass.')


def verify_cyclic14():
    data=read(R2/'cyclic_14_3_all.json')
    shared={}
    checked=0
    for s in range(14):
        t=min(s*g%14 for g in range(1,14) if gcd(g,14)==1)
        g=next(g for g in range(1,14) if gcd(g,14)==1 and t*g%14==s)
        tally=Counter()
        den=0
        for mask,w in data['laws'][str(t)]:
            pts={i*g % 14 for i in old_points(mask,13)}
            assert w>0 and 1<=counts(pts,14)[s]<=3
            den+=w
            for i in pts-{0}:
                tally[i,i]+=w
            for pair in combinations(sorted(pts-{0}),2):
                tally[pair]+=w
        for i in range(1,14):
            for j in range(i,14):
                v=F(tally[i,j],den)
                assert shared.setdefault((i,j),v)==v
        checked+=len(data['laws'][str(t)])
    print(f'Z/14: all 14 targets with K=3, {checked} unit-image atoms agree.')


if __name__=='__main__':
    from verify_empty import verify as verify_empty
    verify_empty()
    verify_phase()
    verify_cycle()
    verify_old(2,2)
    verify_old(3,1)
    verify_cyclic14()
