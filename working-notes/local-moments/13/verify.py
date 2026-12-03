"""Exact checks for round 13. No search code or numerical libraries are loaded."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read(name):
    return json.loads((HERE / name).read_text())


def rooted_set(mask, m):
    assert isinstance(mask, int) and 0 < mask < 1 << m and mask & 1
    return {i for i in range(m) if mask & (1 << i)}


def sums(a, m):
    return Counter((i + j) % m for i in a for j in a)


def verify_law(m, t, law):
    common = None
    for g in range(1, m):
        moments = Counter()
        total = 0
        for mask, weight in law:
            assert type(weight) is int and weight > 0
            a = {g * i % m for i in rooted_set(mask, m)}
            counts = sums(a, m)
            for s in [0, g, t*g % m]:
                assert 1 <= counts[s] <= 2
            total += weight
            for i in a - {0}:
                moments[i, i] += weight
            for pair in combinations(sorted(a - {0}), 2):
                moments[pair] += weight
        assert total > 0
        if common is not None:
            assert common == moments
        common = moments
    return len(law)*(m-1)


def verify_cycle(m):
    docs = read(f'cycle{m}.json')
    orbit_family = {}
    for t in map(int, docs):
        orbit = {tuple(sorted((g, g*t % m))) for g in range(1, m)}
        for pair in orbit:
            assert pair not in orbit_family
            orbit_family[pair] = t
    assert set(orbit_family) == set(combinations(range(1, m), 2))

    # Recover all transferable two-point bans by evaluating the rows of {0,i,j}.
    bans = []
    for i, j in combinations(range(1, m), 2):
        conflict = [s for s, count in sums({0, i, j}, m).items() if count > 2]
        if conflict:
            bans.append((i, j, conflict[0]))
    ban_masks = [(1 << i) | (1 << j) for i,j,_ in bans]
    survivors = []
    for mask in range(1, 1 << m, 2):
        if all(mask & c != c for c in ban_masks):
            a = rooted_set(mask, m)
            survivors.append((a, sums(a, m)))
    print(f'Z/{m}: {1 << (m-1)} rooted sets, {len(bans)} supplied bans, {len(survivors)} surviving sets')
    for key, doc in docs.items():
        t = int(key)
        if 'law' in doc:
            atoms = verify_law(m, t, doc['law'])
            print(f'  ratio {t}: feasible, {atoms} atoms summed over unit images')
            continue
        assert (m, t) == (doc['m'], doc['t'])
        terms = [(frozenset(c), frozenset(d), v) for c,d,v in doc['terms']]
        assert all(type(v) is int and 1 <= len(c) == len(d) <= 2 for c,d,v in terms)
        def value(a):
            return sum(v * (int(c <= a) - int(d <= a)) for c,d,v in terms)
        legal = [a for a,counts in survivors if 1<=counts[1]<=2 and 1<=counts[t]<=2]
        delta = doc['margin']
        assert delta > 0 and min(map(value, legal)) == delta
        # On any other atom one supplied quadratic ban pays the full possible deficit.
        penalty = delta + sum(abs(v) for _,_,v in terms)
        coeff = Counter()
        for g in range(1, m):
            coeff[()] -= delta
            for c,d,v in terms:
                coeff[tuple(sorted(g*i % m for i in c))] += v
                coeff[tuple(sorted(g*i % m for i in d))] -= v
            for i,j,s in bans:
                coeff[i,j] += penalty
        for i,j,s in bans:
            assert sums({0,i,j},m)[s] > 2
            coeff[i,j] -= (m-1)*penalty
        assert coeff.pop(()) == -(m-1)*delta and not any(coeff.values())
        print(f'  ratio {t}: infeasible, {len(legal)} reduced atoms, integer minimum {delta}, Farkas sum {-(m-1)*delta}')


def check_mask(name, n, ratios):
    # First compute the amplitudes by the formula for the intersection of two
    # block-adoption events. Later enumerate raw proposals without this formula.
    edges = {frozenset(ij): F(r) for ij,r in ratios.items()}
    blocks = [frozenset([i]) for i in range(n)] + list(edges)
    def conflict(a,b):
        return bool(a & b) or any(frozenset([i,j]) in edges for i in a for j in b)
    neighbors = [{j for j,b in enumerate(blocks) if j!=k and conflict(a,b)}
                 for k,a in enumerate(blocks)]
    degree = max(sum(i in e for e in edges) for i in range(n))
    floor = 16*(2+degree)*(2+max(1,max(edges.values())))
    u = 1
    while u < floor:
        u *= 2
    t = F(1,u**32)
    beta = F(1,u**6)
    pi = [t*(1-t)**len(nb) for nb in neighbors]
    weights = [{} for i in range(n)]
    for k in range(n,len(blocks)):
        i,j = sorted(blocks[k])
        weights[i][k] = F(u**16)
        weights[j][k] = edges[blocks[k]] / (pi[k]*u**16)
    for i in range(n):
        mass = sum(pi[k]*w for k,w in weights[i].items())
        weights[i][i] = (1-mass)/pi[i]
        assert mass <= F(1,u**15)
    fixes = []
    for i,j in combinations(range(n),2):
        if frozenset([i,j]) in edges:
            continue
        c = sum(a*b*pi[k]*pi[l]/(1-t)**len(neighbors[k]&neighbors[l])
                for k,a in weights[i].items() for l,b in weights[j].items()
                if l not in neighbors[k])
        if c != 1:
            fixes.append((i,j,(1/c-1)/beta))
    # Enumeration uses only the induced distance between proposed blocks.
    # Collect identical vertex states, then enumerate the correction signs.
    base = Counter()
    for proposals in product([False,True], repeat=len(blocks)):
        proposed = [k for k,v in enumerate(proposals) if v]
        adopted = []
        for k in proposed:
            a = blocks[k]
            other = set().union(*(blocks[l] for l in proposed if l!=k))
            if a.isdisjoint(other) and not any(len(e & a) and len(e & other) for e in edges):
                adopted.append(k)
        state = tuple(sum((weights[i].get(k,0) for k in adopted), F(0)) for i in range(n))
        base[state] += t**len(proposed)*(1-t)**(len(blocks)-len(proposed))
    assert sum(base.values())==1
    first = Counter()
    second = Counter()
    raw = Counter()
    for state, prob in base.items():
        active = {i for i,x in enumerate(state) if x}
        assert all(sum(i in e and e<=active for e in edges)<=1 for i in active)
        for i,j in combinations(range(n),2):
            raw[i,j] += prob*state[i]*state[j]
        for signs in product([-1,1], repeat=len(fixes)):
            z = list(state)
            weight = prob/(2**len(fixes))
            for (i,j,a),sign in zip(fixes,signs):
                z[i] *= 1+beta*sign
                z[j] *= 1+a*sign
            assert all(0<=v<=u**33 for v in z)
            for i,x in enumerate(z):
                first[i] += weight*x
            for i,j in combinations(range(n),2):
                second[i,j] += weight*z[i]*z[j]
    assert all(first[i]==1 for i in range(n))
    assert all(v==edges.get(frozenset(ij),1) for ij,v in second.items())
    assert fixes and any(v!=second[ij] for ij,v in raw.items())
    print(f'{name}: {2**len(blocks)} proposals x {2**len(fixes)} sign states, {len(second)} exact pairs; removing corrections fails')


def cyclic_budget(m):
    # Rational check of the coefficient of p^2 in V_s, independently using
    # sorted unordered pairs for all s (p is the positive quadratic root).
    points = range(1,m)
    edges = list(combinations(points,2))
    def forbidden(i,j):
        return (i+j)%m==0 or (2*i-j)%m==0 or (2*j-i)%m==0
    by_sum = {s:[] for s in range(m)}
    for i,j in edges:
        by_sum[(i+j)%m].append((i,j))
    correction_degree = Counter()
    for s in range(1,m):
        pairs = by_sum[s]
        bad = {e for e in pairs if forbidden(*e)}
        assert len(pairs)==(m-3)//2
        ratios = {e:int(e not in bad) for e in pairs}
        if bad:
            h=s*pow(2,-1,m)%m
            candidates = [tuple(sorted(((h-k)%m,(h+k)%m))) for k in (1,2,3)]
            e = next(e for e in candidates if ratios.get(e))
            ratios[e] += len(bad)
            correction_degree.update(e)
        assert sum(ratios.values())==(m-3)//2 and max(ratios.values())<=4
    assert max(correction_degree.values(),default=0)<=6
    for i,j in edges:
        if not forbidden(i,j):
            assert max(sums({0,i,j},m).values())<=2
    print(f'Z/{m}: all ordinary weights balanced; all permitted root+two sets have upper bound 2')


if __name__ == '__main__':
    from verify_hierarchy import verify as verify_hierarchy
    verify_hierarchy()
    check_mask('path',4,{(0,1):0,(1,2):F(3,2),(2,3):F(1,4)})
    check_mask('triangle with leaf',4,{(0,1):3,(0,2):0,(1,2):F(2,3),(2,3):1})
    for m in [41,45,49,51,63,81]:
        cyclic_budget(m)
    for m in [17,19]:
        verify_cycle(m)
    for m in [17,19]:
        previous = read(f'../09/cycle_{m}.json')
        print(f'Z/{m}: positive singleton control, {verify_law(m,1,previous["law"])} unit-image atoms')
    corrupt = [list(entry) for entry in read('cycle19.json')['2']['law']]
    corrupt[0][1] += 1
    try:
        verify_law(19,2,corrupt)
    except AssertionError:
        print('Z/19: corrupted feasible law rejected')
    else:
        raise AssertionError('weight perturbation survived')
