"""Integer cuts for two moves sharing one root. No external packages."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import prod


def form(a, b, weight):
    return (a * a * weight, a * b * weight, b * b * weight)


def add(u, v, sign=1):
    return tuple(x + sign * y for x, y in zip(u, v))


def matrices():
    roots = [form(1, k, F(1, 1 + k*k)) for k in range(4)]
    ident = (1, 0, 1)
    low = [add(ident, q, -1) for q in roots]
    core = roots + low + [form(3, 1, F(1, 2)), form(2, 1, F(1)),
                          form(3, 1, F(1, 5)), form(1, 1, F(1))]
    assert add(core[8], roots[1]) == add(core[9], roots[0])
    assert add(core[10], roots[2]) == add(core[11], roots[0])
    # Decompose each destination sum into two further rank-one pairs.
    for idx, slopes in [(8, (2, 4)), (10, (3, 5))]:
        a, b, c = total = add(low[0], core[idx])
        for k in slopes:
            coef = (a*c-b*b) / (c-2*b*k+a*k*k)
            first = form(1, k, coef)
            core.extend([first, add(total, first, -1)])
    return core


def mass(q, r):
    a, b, c = q
    return a + 2*r*b + r*r*c


def centers():
    vals = [5642, 6137, 7036, 7841, 4358, 3863, 2964, 2159,
            10182, 10677, 11358, 12752, 6271, 8269, 5850, 8690,
            7467, 8249, 6732, 8984]
    pairs = defaultdict(list)
    for i,j in combinations_with_replacement(range(len(vals)),2):
        pairs[vals[i]+vals[j]].append((i,j))
    repeated = {s:len(v) for s,v in pairs.items() if len(v)>1}
    assert repeated == {10000:4, 14540:4, 15716:4, 16319:2, 18394:2}
    assert min(abs(s-c) for s in pairs for c in vals) == 26
    moves = Counter(v-y for y in vals[:4] for v in vals if v>=y)
    assert {d:k for d,k in moves.items() if k>1}=={0:4,4540:2,5716:2}
    assert moves[6319]==moves[8394]==0
    return vals, pairs


FORMS = matrices()
AXIS = next(r for r in range(1, 100) if min(mass(q,r) for q in FORMS) > 0
            and len({mass(q,r) for q in FORMS}) == len(FORMS))
CENTERS, TYPES = centers()
FILTER_PAIRS = [pair for f in (10000,14540,15716) for pair in TYPES[f]]


def mod(x, p):
    x = F(x)
    return (x.numerator * pow(x.denominator, -1, p)) % p


def coeffs(p):
    curves = []
    for q in FORMS:
        a,b,c = q
        assert a*c == b*b
        curves.append((mod(a+AXIS*b,p), mod(b+AXIS*c,p), mod(1/mass(q,AXIS),p)))
    ks = [k for _,_,k in curves]
    assert len(set(ks)) == len(ks) and all((k+l)%p for k in ks for l in ks)
    return curves


def data(i, j, curves, p):
    uv = [(a*i+b*j)%p for a,b,k in curves]
    raw = [4*p*u + k*u*u%p for u,(_,_,k) in zip(uv,curves)]
    return uv, raw


def carry_corrections(raw):
    # Independent correcting roles: X1,X2,X3, E0,E1 and four high partners.
    delta = [0] * len(raw)
    target = raw[0] + raw[4]
    for j in range(1,4):
        delta[4+j] = target - raw[j] - raw[4+j]
    for v,b,first in ((8,1,12),(10,2,16)):
        delta[v+1] = raw[v] + raw[b] - raw[0] - raw[v+1]
        f = target + raw[v] - raw[0]
        for k in (first,first+2):
            delta[k+1] = f - raw[k] - raw[k+1]
    return tuple(delta)


def select_records(p, sample):
    """Select one carry class, then keep donors while each marked channel stays injective."""
    curves = coeffs(p)
    carries = Counter()
    for i,j in sample:
        _,raw = data(i,j,curves,p)
        carries[carry_corrections(raw)] += 1
    delta, before = carries.most_common(1)[0]
    groups = [set() for q in curves]
    images = {pair: {} for pair in FILTER_PAIRS}
    donors = []
    for i,j in sample:
        uv,raw = data(i,j,curves,p)
        if carry_corrections(raw) != delta:
            continue
        emerging = {}
        for a,b in FILTER_PAIRS:
            cand = []
            if uv[a] not in groups[a]:
                cand.extend((uv[a],v) for v in groups[b]|{uv[b]})
            if uv[b] not in groups[b]:
                cand.extend((u,uv[b]) for u in groups[a])
            part = {}
            for u,v in cand:
                key = ((u+v)%p, (curves[a][2]*u*u+curves[b][2]*v*v)%p)
                if key in part or key in images[a,b]:
                    break
                part[key] = (u,v)
            else:
                emerging[a,b] = part
                continue
            break
        else:
            for pair, entries in emerging.items():
                images[pair].update(entries)
            for h,u in zip(groups,uv):
                h.add(u)
            donors.append((i,j,raw))
    return curves, delta, groups, donors, before


def verify(p, sample):
    curves, delta, groups, donors, before = select_records(p, sample)
    band = 64*p*p
    base = [c*band+d for c,d in zip(CENTERS,delta)]
    bands = [{base[k]+4*p*u+curves[k][2]*u*u%p for u in us}
             for k,us in enumerate(groups)]
    pts = sorted(set.union(*bands))
    assert len(pts) == sum(map(len,bands))
    sums = Counter(a+b for a,b in combinations(pts,2))
    diffs = Counter(b-a for a,b in combinations(pts,2))
    ordered = Counter({n:2*m for n,m in sums.items()})
    ordered.update(2*a for a in pts)
    assert max(ordered.values()) <= 8
    gap_uses = Counter()
    shifts = [set(),set()]
    targets = set()
    point_set = set(pts)
    for i,j,raw in donors:
        a = [x+y for x,y in zip(base,raw)]
        t = a[0]+a[4]
        assert t not in targets
        targets.add(t)
        L = t//2+1
        high = {y for y in pts if L<=y<4*L}
        assert {y for y in high if y<=t and t-y in pts} == set(a[:4])
        assert sums[t] == 4 and 10000*band<=t<20000*band
        for idx,(v,b,first) in enumerate(((8,1,12),(10,2,16))):
            d = a[v]-a[0]
            shifts[idx].add(d)
            assert a[b]+d == a[v+1] and {a[v],a[v+1]} <= high
            f = t+d
            assert 2*L<=f<4*L and sums[f]==4
            assert {tuple(sorted((a[4],a[v]))), tuple(sorted((a[4+b],a[v+1]))),
                    tuple(sorted(a[first:first+2])),tuple(sorted(a[first+2:first+4]))} == {
                    (y,f-y) for y in pts if y<f-y and f-y in point_set}
            assert sum(y<f-y and f-y in high for y in high)==2
        gap_uses[a[10]-a[8]] += 1
    # All receivers in this small target band have the same high set.
    first = min(targets)
    L0 = first//2+1
    high = {y for y in pts if L0<=y<4*L0}
    high_counts = Counter(a+b for a,b in combinations(high,2))
    returning = defaultdict(int)
    for j,root_band in enumerate(bands[:4]):
        for y in root_band:
            for z in high:
                if z>y:
                    returning[z-y] |= 1<<j
    for t in targets:
        L = t//2+1
        assert {y for y in pts if L<=y<4*L} == high
        assert all(L<=y<=t for pool in bands[:4] for y in pool)
        for d,mask in returning.items():
            if 2*L<=t+d<4*L:
                assert high_counts[t+d] + mask.bit_count() <= 4
    choices = prod(map(len,bands[:4]))
    assert len(gap_uses)<=p
    print(f'p={p} parameters={len(sample)} largest_carry_class={before} points={len(pts)} '
          f'targets={len(targets)} shifts={list(map(len,shifts))} gaps={len(gap_uses)} '
          f'max_gap_use={max(gap_uses.values())} max_r={max(ordered.values())} '
          f'max_b={max(diffs.values())} cartesian_choices_per_target={choices}')


if __name__ == '__main__':
    print('r',AXIS,'centers',CENTERS,'masses',','.join(str(mass(q,AXIS)) for q in FORMS))
    print('repeated band sums', {s:v for s,v in TYPES.items() if len(v)>1})
    # Small instances use the most common carry class and direct finite pruning.
    for prime in (137, 257, 421):
        verify(prime,[(i,j) for i in range(prime) for j in range(prime)])
    print('one prescribed field gap parameter')
    prime = 1009
    verify(prime, [(i,(109-3*i)%prime) for i in range(prime)])
