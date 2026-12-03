"""Finite exhaustive checks. Python 3 standard library, one process."""
from collections import Counter
from itertools import product, combinations_with_replacement, combinations, permutations
from math import gcd
from fractions import Fraction
import os
import sys


def digits(n, base, length):
    result = []
    for _ in range(length):
        n, digit = divmod(n, base)
        result.append(digit)
    return result


def integer(ds, base):
    n = 0
    for d in reversed(ds):
        n = n * base + d
    return n


def interleave(x, y, p, k):
    return integer([a for pair in zip(digits(x, p, k), digits(y, p, k)) for a in pair], p)


def hist_integer(points):
    a = sorted(points)
    hist = [0] * (2 * a[-1] + 1)
    for x in a:
        for y in a:
            hist[x + y] += 1
    return hist


def nzeros(hist, limit):
    return hist[:limit].count(0) + max(0, limit - len(hist))


def ring(p, k, kind):
    q = p ** k
    if kind == 'Z':
        return q, lambda x, y: (x + y) % q, lambda x, y: x * y % q
    vectors = [digits(n, p, k) for n in range(q)]

    def add(x, y):
        return integer([(a + b) % p for a, b in zip(vectors[x], vectors[y])], p)

    def mul(x, y):
        coeff = [0] * (2*k - 1)
        for i, a in enumerate(vectors[x]):
            for j, b in enumerate(vectors[y]):
                coeff[i+j] += a*b
        if kind == 'field':  # X^3=2 in F_7 or X^3=X+1 in F_3
            assert k in (1, 3)
            for i in range(len(coeff) - 1, k - 1, -1):
                if p == 7:
                    coeff[i-k] += 2*coeff[i]
                else:
                    coeff[i-k] += coeff[i]
                    coeff[i-k+1] += coeff[i]
        return integer([a % p for a in coeff[:k]], p)

    return q, add, mul


def plane_hist(points, add_table, q):
    hist = [0] * (q*q)
    for x, y in points:
        horizontal, vertical = add_table[x], add_table[y]
        for z, w in points:
            hist[horizontal[z]*q + vertical[w]] += 1
    assert sum(hist) == len(points)**2
    return hist


def curve_tests():
    print('RING  k  size  group-min,max  encoded-union-size,holes,peak')
    for kind in ('Z', 'series', 'field'):
        encoded = set()
        for k in ((1, 3) if kind == 'field' else (1, 2, 3)):
            p = 7
            q, add, mul = ring(p, k, kind)
            if kind == 'Z':
                slopes = [42, 84, 28, 168, 24, 462, 22]
                slopes = [c % q for c in slopes]
            elif kind == 'series':
                slopes = [integer(ds[:k], p) for ds in ([0,6], [0,5], [0,4],
                          [0,3,3], [3,3], [0,3,2], [1,3])]
            else:
                slopes = [1, 3, 5]
            points = {(x, mul(c, mul(x, x))) for x in range(q) for c in slopes}
            table = [[add(x, y) for y in range(q)] for x in range(q)]
            hist = plane_hist(points, table, q)
            assert min(hist) >= 1
            if kind == 'field':
                assert max(hist) <= 18 and len(points) == 3*q - 2
            encoded |= {interleave(x, y, p, k) for x, y in points}
            ih = hist_integer(encoded)
            print(kind, k, len(points), (min(hist), max(hist)),
                  (len(encoded), nzeros(ih, q*q), max(ih)))
            if kind == 'field' and k == 3:
                cutoff = 7**4
                section = {v for v in encoded if v < cutoff}
                assert len(section) == 19
                print('cubic-middle section, covered/targets:', len(section),
                      cutoff - nzeros(hist_integer(section), cutoff), cutoff)
    print('critical branch: input precision k, test precision m, maximum distinct low roots')
    for k in (1, 2, 3):
        row = []
        for m in range(k, 2*k + 1):
            modulus = 7**m
            fibers = {}
            for x in range(modulus):
                y = 2*x*x % modulus
                fibers.setdefault(y, set()).add(x % 7**k)
            row.append(max(map(len, fibers.values())))
        assert row[-1] <= 2
        assert row[0] >= 7**(k//2)
        print(k, row)


def digit_tests():
    f = [0, 1]
    for _ in range(20):
        f.append(f[-1] + f[-2])
    print('CHEN  m  exceptional-positive  peak-below-cutoff  all-ones-target-count  total-excess-above-five')
    for m in range(1, 9):
        bound = 4**m
        e = {sum(d * 4**j for j, d in enumerate(ds)) for ds in product(range(2), repeat=m)}
        h = hist_integer(e | {2*x for x in e})
        assert min(h[:bound]) >= 1
        exc = sum(v != 2 for v in h[1:bound])
        assert exc == 5*3**(m-1) - f[2*m+1] - 2
        excess = sum(max(v-5,0) for v in h[:bound])
        assert excess >= bound - 4*len(e) - 3*(exc+1)
        assert max(h[:bound]) == 2**m+1
        print(m, exc, max(h[:bound]), h[(bound-1)//3], excess)
    print('DFA  m  nonempty-rules  min-peak with size>=2^(m/2)  witness-set-size')
    for m in (4, 6, 8):
        counts, dense = [], []
        for trans in product(range(2), repeat=4):
            for accept in (1, 2, 3):
                points = []
                for n in range(2**m):
                    state = 0
                    for bit in digits(n, 2, m):
                        state = trans[2*state+bit]
                    if accept >> state & 1:
                        points.append(n)
                if not points:
                    continue
                peak = max(hist_integer(points))
                counts.append(peak)
                for ell in range(1, m+1):
                    blocks = (m + ell - 1)//ell
                    assert len(points) <= 2**(blocks-1 + ell*(peak.bit_length()-1))
                if len(points)**2 >= 2**m:
                    dense.append((peak, len(points)))
        print(m, len(counts), *min(dense))


def fold_tests():
    print('FOLD  stage  radius  signed-peak  folded-peak  folded-diff-peak  covered[0,radius]')
    a = {0, 1}
    for k in range(1, 17):
        h = Counter(x+y for x in a for y in a)
        assert all(v == 1 for v in Counter(x + y for x, y in combinations_with_replacement(sorted(a), 2)).values())
        radius = max(map(abs, a))
        u = sorted({abs(x) for x in a})
        hu = Counter(x+y for x in u for y in u)
        dif = Counter(y-x for x, y in combinations(u, 2))
        assert max(hu.values()) <= 6 and max(dif.values(), default=0) <= 3
        if k in (2, 4, 8, 12, 16):
            print(k, radius, max(h.values()), max(hu.values()), max(dif.values()),
                  sum(n <= radius for n in hu))
        b = 1
        while b in h and -b in h:
            b += 1
        sign = 1 if b not in h else -1
        a |= {sign*(b+3*radius), -sign*3*radius}


def height_tests():
    print('HEIGHT RELAXATION: H, least max r on [0,H) for heavy indicator with adjacent covering')
    for H in (6, 10, 14, 18):
        best = H
        count = 0
        witness = None
        for mask in range(1, 1 << H, 2):
            s = [j for j in range(H) if mask >> j & 1]
            v = hist_integer(s)
            v += [0]*max(0, H-len(v))
            if any(v[n] + (v[n-1] if n else 0) == 0 for n in range(H)):
                continue
            peak = max(v[:H])
            if peak < best:
                best, count, witness = peak, 0, s
            if peak == best:
                count += 1
        print(H, best, count, witness)
    print('CRT: D,E,prime,curve-size; maxima over every unit, every cyclic interval start (1/4,1/8,1/16)')
    for D, E, p in ((11, 13, 11), (19, 23, 19), (29, 31, 29)):
        M = D*E
        inverse = pow(D, -1, E)
        G = {(x + D*((x*x % p - x)*inverse % E)) % M for x in range(p)}
        row = []
        for ell in (M//4, M//8, M//16):
            high = 0
            for unit in range(1, M):
                if gcd(unit, M) > 1:
                    continue
                occupied = {unit*x % M for x in G}
                window = sum(x < ell for x in occupied)
                high = max(high, window)
                for start in range(M-1):
                    window += ((start+ell) % M in occupied) - (start in occupied)
                    high = max(high, window)
            row.append(high)
        print(D,E,p,len(G),row)


def adjacent_search(cap, target=None, node_limit=None):
    # m[j] contains sum positions with at least j+1 ordered representations.
    states = [(1, (1,) + (0,)*(cap-1), 0)]
    best = visited = 0
    witness = 0
    while states:
        points, levels, last = states.pop()
        visited += 1
        if visited % 16384 == 0 and os.getloadavg()[0] > 18:
            raise SystemExit('Load exceeds 18; stop the search.')
        adjacent = levels[0] | (levels[0] << 1)
        first_gap = (adjacent ^ (adjacent + 1)).bit_length() - 1
        if first_gap > best:
            best, witness = first_gap, points
        if target is not None and best >= target:
            break
        if node_limit is not None and visited >= node_limit:
            break
        for x in range(last+1, first_gap+1):
            off = points << x
            if off & levels[cap-2]:
                continue
            higher = tuple(hi | (off & lo) for hi, lo in zip(levels[2:], levels))
            # The diagonal 2*x exceeds every sum involving an earlier point.
            updated = (levels[0] | off | (1 << (2*x)), levels[1] | off) + higher
            states.append((points | (1 << x), updated, x))
    actual = [i for i in range(witness.bit_length()) if witness >> i & 1]
    h = hist_integer(actual)
    assert max(h) <= cap
    assert all((i < len(h) and h[i]) or (0 < i <= len(h) and h[i-1]) for i in range(best))
    assert all(i >= len(h) or h[i] == 0 for i in (best-1, best))
    return visited, best, actual


def threshold_tests():
    print('HEAVY BOXES  global-cap, visited, first-gap, witness')
    for cap, target in [(2, None), (3, None), (4, 320)]:
        result = adjacent_search(cap, target)
        print(cap, *result)
        if cap <= 3:
            assert result[:2] == {2:(26,23), 3:(277,46)}[cap]
    # A genuinely different check: grow the full list of allowed children from
    # each set using ordinary integer convolutions, with no bit representation.
    for cap in (2, 3):
        batch = [(0,)]
        count = best = 0
        while batch:
            next_batch = []
            for pts in batch:
                count += 1
                cov = {x+y+c for x in pts for y in pts for c in (0,1)}
                gap = min(set(range(2*pts[-1]+3)) - cov)
                best = max(best, gap)
                for x in range(pts[-1]+1, gap+1):
                    candidate = pts + (x,)
                    if max(hist_integer(candidate)) <= cap:
                        next_batch.append(candidate)
            batch = next_batch
        assert (count,best) == {2:(26,23), 3:(277,46)}[cap]
    b = [-15,-6,-5,0,2,14,18]
    assert len({x+y for x,y in combinations_with_replacement(b,2)}) == 28
    assert hist_integer(sorted(map(abs,b)))[20] == 6


def howe_sample():
    # The sets here include every candidate in (3.2)-(3.3), before selection.
    # Anchors satisfy the stage-disjointness test of Howe et al., (3.4)-(3.5).
    from bisect import bisect_left
    A, B, anchors = set(), set(), []
    for k in range(3, 6):
        q = 3**k
        p = 1 << q.bit_length()
        U = next(p*p+a for a in range(p) if all((p*p+a+s*q-u-j*oldq) % oldp
                 for oldp,oldq,u,v in anchors for s in range(3) for j in range(3)))
        V = next(p*p+b for b in range(q) if all((p*p+b+s*p-v-j*oldp) % oldq
                 for oldp,oldq,u,v in anchors for s in range(2) for j in range(2)))
        aa = {U+p*x+s*q for x in range(261*q) for s in range(3)}
        bb = {V+q*y+s*p for y in range(261*p) for s in range(2)}
        assert not (aa & A or bb & B)
        A.update(aa)
        B.update(bb)
        anchors.append((p,q,U,V))
    print('HOWE candidate envelopes  M, i, full-window A,B counts, lattice upper A,B')
    A, B = sorted(A), sorted(B)
    for M in (1024,8192):
        for i in (1,4,16,64):
            lo,hi = i*M,(i+1)*M
            na = bisect_left(A,hi)-bisect_left(A,lo)
            nb = bisect_left(B,hi)-bisect_left(B,lo)
            active = [(p,q) for p,q,u,v in anchors if p*p<hi and 263*p*p>=lo]
            ua = sum(3*((M+p-1)//p) for p,q in active)
            ub = sum(2*((M+q-1)//q) for p,q in active)
            assert na <= ua and nb <= ub
            print(M,i,na,nb,ua,ub)


def weighted_digits():
    # Store twice each local weight, including the zero weight's digit w(0)=1.
    # Repeated multiplication computes all coefficients with one common denominator.
    print('FRACTIONAL DIGITS  base, length, tested, covers, least global peak, minimizer (weights x2)')
    for b, m in ((2,4),(2,6),(2,8),(3,2),(3,3),(4,2)):
        alphabet = [(2,)+tail for tail in product((0,1,2), repeat=b-1)]
        local = {}
        for w in alphabet:
            h = [0]*(2*b-1)
            for a in range(b):
                for d in range(b):
                    h[a+d] += w[a]*w[d]
            local[w] = h
        candidates = covers = 0
        best = witness = None
        denom, N = 4**m, b**m
        def extend(i, place, history, coeff):
            nonlocal candidates, covers, best, witness
            if i == m:
                candidates += 1
                if not all(coeff[h] + (coeff[h-1] if h else 0) >= denom for h in range(N)):
                    return
                covers += 1
                v = max(coeff)
                if best is None or v < best:
                    best, witness = v, history
                return
            for w in alphabet:
                res = [0] * (len(coeff) + place*(len(local[w])-1))
                for d, mass in enumerate(local[w]):
                    if mass:
                        for j, cv in enumerate(coeff):
                            res[j+place*d] += mass*cv
                extend(i+1, place*b, history+(w,), res)
        extend(0, 1, (), [1])
        assert candidates == len(alphabet)**m
        # Independently convolve the winning full integer sequence.
        raw = []
        for n in range(N):
            val = 1
            for w,d in zip(witness,digits(n,b,m)):
                val *= w[d]
            raw.append(val)
        direct = [0]*(2*N-1)
        for i,x in enumerate(raw):
            for j,y in enumerate(raw):
                direct[i+j] += x*y
        assert max(direct) == best
        print(b,m,candidates,covers,Fraction(best,denom),witness)



def three_slopes(p):
    squares = {x*x % p for x in range(p)}
    excluded = {(p-1), (-3) % p, -pow(3, -1, p) % p}
    omega = next(x for x in range(2, p) if x not in squares | excluded)
    return (1, omega, 2*omega*pow(1+omega, -1, p) % p)


def coherent_models():
    print('COHERENT INTEGER BLOCKS: p, modulus, complete paths, all stops, half-block points, holes, integer peak')
    paths, stops, base = {0}, {0}, 1
    cut = [1]
    for level, p in enumerate((7, 11, 13), start=1):
        prior_stops = stops.copy()
        slopes = three_slopes(p)
        next_paths = set()
        for prefix in paths:
            shift = (prefix*prefix + 3*prefix + 1) % p
            block = {x + p*((c*x*x + shift) % p) for c in slopes for x in range(p)}
            assert len(block) == 3*p-2 and sum(v < p for v in block) <= 6
            next_paths.update(prefix + base*v for v in block)
        assert len(next_paths) == len(paths) * (3*p-2)
        paths = next_paths
        stops |= paths
        half_points = sum(x < base*p for x in stops)
        assert half_points <= 7 * len(prior_stops)
        assert {x % base for x in stops} == prior_stops
        base *= p*p
        cut.append(base)
        if level <= 2:
            ih = hist_integer(stops)
            missing, peak = nzeros(ih, base), max(ih)
            modular_peak = max(sum(ih[j::base]) for j in range(base))
            assert modular_peak <= 2*peak
            left = sum(Fraction(m, len({x % m for x in stops})**2) for m in cut)
            assert left * len(stops)**2 <= 6 * base * modular_peak
        else:
            missing, peak = 'unmeasured', 'unmeasured'
        print(p, base, len(paths), len(stops), half_points, missing, peak)

    p = 7
    slopes = three_slopes(p)
    first = {(x, c*x*x % p) for c in slopes for x in range(p)}
    pts = []
    for x,y in first:
        shift = (x*x + 3*y + 1) % p
        pts.extend((x,y,z,(w+shift) % p) for z,w in first)
    group = Counter(tuple((u+v) % p for u,v in zip(a,b)) for a in pts for b in pts)
    assert len(pts) == (3*p-2)**2 and len(group) == p**4 and max(group.values()) <= 18**2
    ih = hist_integer([integer(row, p) for row in pts])
    print('COHERENT FIELD: p, coordinate pairs, points, group min/max, encoded holes and real peak')
    print(p, 2, len(pts), min(group.values()), max(group.values()), nzeros(ih, p**4), max(ih))


def protected_digits():
    print('DIRECT COMPLEMENTS: radices, interval, protected targets, all thinnings, least peak covering protected targets')
    for radices in ((2,2,2,2), (2,3,2,2), (3,2,2,2), (2,2,2,3,2)):
        u, v, N = {0}, {0}, 1
        for i, g in enumerate(radices):
            if i % 2:
                v = {n+N*d for n in v for d in range(g)}
            else:
                u = {n+N*d for n in u for d in range(g)}
            N *= g
        g,h = radices[:2]
        B = g*h
        single = {n for n in range(N) if n % B == 2*g-1}
        first = {x for x in u if x % B == g-1}
        second = {x for x in v if x % B == g}
        assert {x+y for x in first for y in second} == single
        assert len(first)*len(second) == len(single) == N//B
        assert not single & ({x+y for x in u for y in u} | {x+y for x in v for y in v})
        pts = sorted(u | v)
        best = 2*N
        for mask in range(1 << len(pts)):
            sub = {x for j,x in enumerate(pts) if mask >> j & 1}
            if not sub:
                continue
            hist = hist_integer(sub)
            if all(n < len(hist) and hist[n] for n in single):
                assert first | second <= sub
                best = min(best, max(hist))
        assert best >= max(len(first), len(second))
        print(radices, N, len(single), 1 << len(pts), best)



def scaffold_stages(last, L):
    """Specialization with one auxiliary residue. Local covering needs L >= 16."""
    past_a, past_b = [], []
    stages = []
    B0 = 2*(L+1)
    K0 = 2*B0+1
    for k in range(last+1):
        q = 3*9**k
        p = 1 << q.bit_length()
        X = p*q
        next_q, next_p = 9*q, 1 << (9*q).bit_length()
        assert max(Counter(a % q for a in past_a).values(), default=0) <= K0
        assert max(Counter(b % p for b in past_b).values(), default=0) <= K0
        ca = Counter(a % next_q for a in past_a)
        cb = Counter(b % next_p for b in past_b)
        arows, brows = [], []
        for x in range(q):
            ys = range((p*x+q-1)//q, (p*(x+1)+q-1)//q)
            for z in range(L+1):
                al = [X+p//2+p*x+X*z+s*p//4 for s in (0,1)]
                bl = [X+q//3+q*y+X*z for y in ys]
                bl = [b for b in bl if cb[b % next_p] <= K0-B0]
                if bl and all(ca[a % next_q] <= K0-B0 for a in al):
                    arows.extend(al[:len(bl)])
                    brows.extend(bl)
        assert all(abs(a-b) <= 2*p for a,b in zip(arows,brows))
        assert all(a % (p//4) == 0 for a in arows)
        assert all(b % (q//3) == 0 for b in brows)
        assert len(set(arows)) == len(set(brows)) == len(arows) == len(brows)
        assert not set(past_a).intersection(arows) and not set(past_b).intersection(brows)
        past_a.extend(arows)
        past_b.extend(brows)
        stages.append((X,p,q,arows,brows))
    return stages


def mixed_array(a,b):
    h = [0]*(max(a) + max(b) + 1)
    for x in a:
        for y in b:
            h[x+y] += 1
    assert sum(h) == len(a)*len(b)
    return h


def profile_test():
    print('HEAVY PROFILE: finite scaffold  k, X, matched points each, local-window holes, peak')
    # L=20 gives the local guarantee [16X,20X]; continuous inter-stage
    # covering in the theorem uses L=2304. Compute every local ordered sum.
    L = 20
    stages = scaffold_stages(2, L)
    for k,(X,p,q,arows,brows) in enumerate(stages):
        h = mixed_array(arows,brows)
        holes = h[16*X:L*X+1].count(0)
        assert holes == 0 and len(h) > L*X
        print(k,X,len(arows),holes,max(h))
    # One actual full-length stage with the theorem's L, tested in [16X,LX].
    X,p,q,aa,bb = scaffold_stages(0,2304)[0]
    h = mixed_array(aa,bb)
    assert not h[16*X:2304*X+1].count(0)
    print('full L first block', X,len(aa),min(h[16*X:2304*X+1]),max(h))
    del h
    basea = [a for _,_,_,aa,_ in stages for a in aa]
    baseb = [b for _,_,_,_,bb in stages for b in bb]
    print('HEAVY PROFILE: block m, heights, added points/side, maxima Aextra+Bbase / Abase+Bextra / Aextra+Bextra, self lower')
    # Use all f(j) up to a finite cutoff, allowing direct verification at
    # every target without treating this finite table as an infinite thinning.
    D = [6*j*j+j for j in range(1, 11)]
    for m,P,Q,_,_ in stages[:2]:
        aa = {m*h+P*x for h in D for x in range(Q)}
        bb = {m*h+Q*(P*x//Q) for h in D for x in range(Q)}
        assert len(aa) == len(bb) == Q*len(D)
        assert all(sum(m*h <= a < m*(h+1) for a in aa) == Q for h in D)
        ab = mixed_array(aa,bb)
        assert max(ab) <= 2*max(hist_integer(D))
        ad = mixed_array(aa,baseb)
        bd = mixed_array(basea,bb)
        lower = sum((2*m*D[0]+P*(Q-1)-a) in aa for a in aa)
        assert lower >= Q
        print(m,len(D),len(aa),max(ad),max(bd),max(ab),lower)
    print('H2: finite integers z=0..600, prime, largest modulus, maximum distinct compatible heights (C=4)')
    for p in (2,3):
        moduli = [1]
        while (moduli[-1]*p)**2 <= 4*600:
            moduli.append(moduli[-1]*p)
        peak = 0
        for z in range(601):
            possible = [(d,h) for d in moduli for h in D if d*d <= 4*(z-h) and z-h <= 4*d*d]
            for gamma in range(moduli[-1]):
                hs = {h for d,h in possible if (h-gamma) % d == 0}
                peak = max(peak,len(hs))
        print(p,moduli[-1],peak)



def positive_tower():
    import random
    rng = random.Random(20261130)
    q = 4
    U = V = {0}
    history = set()
    narrow_windows = []
    print('POSITIVE TOWER: q, k, modulus, |C|, modular peak, stopped x active U/V peaks')
    for k in range(1,5):
        place = q**(2*k-2)
        N = q*q*place
        U = {a+place*(x+q*rng.randrange(q)) for a in sorted(U) for x in range(q)}
        extended = set()
        for a in sorted(V):
            lo = rng.randrange(q)
            extended.update(a+place*(lo+q*y) for y in range(q))
        V = extended
        mixed = [0]*N
        for a in U:
            for b in V:
                mixed[(a+b) % N] += 1
        assert min(mixed) == max(mixed) == 1
        C = U | V
        peak = [0]*N
        for a in C:
            for b in C:
                peak[(a+b) % N] += 1
        stopped = [a for a in history if a < N]
        zmax = []
        for w in (U,V):
            zs = [0]*N
            for a in stopped:
                for b in w:
                    zs[(a+b) % N] += 1
            zmax.append(max(zs))
        for r in range(min(2, k-1)+1):
            width = N // q**(2*r)
            occupancy = Counter(x // width for x in U)
            box = max(sorted(occupancy), key=occupancy.get)
            points = [x-box*width for x in U if x // width == box]
            local = hist_integer(points)
            peak_here = max(local)
            n = 2*(N+box*width)+local.index(peak_here)
            assert 2*N <= n < 4*N and max(points)-min(points) < width
            assert 12*peak_here*q**(2*r) >= k-r
            narrow_windows.append((k, r, width, len(points), peak_here, n))
        print(q,k,N,len(C),max(peak),*zmax)
        history.update(e*N+c for c in C for e in range(1,2*q*q+1))
        if k <= 3:
            real = hist_integer(history)
            assert len(real) >= 3*q*q*N and not real[3*N:3*q*q*N].count(0)
            print('positive range incl endpoints/size/holes/peak in range',3*N,3*q*q*N-1,len(history),0,max(real[3*N:3*q*q*N]))
    print('SINGLE U WINDOW: depth, r, width, points, true peak, lifted target')
    for row in narrow_windows:
        print(*row)


def transverse_test():
    print('TWO GRAPHS: ring, p, k, unique mixed min/max, modular self union min/max')
    for kind,p,k in [('Z',2,4),('Z',3,3),('Z',5,3),('Z',7,2),('series',3,3)]:
        q,add,mul = ring(p,k,kind)
        zer = {(x,mul(p,mul(x,x))) for x in range(q)}
        one = {(x,add(x,mul(p,mul(x,x)))) for x in range(q)}
        tab = [[add(a,b) for b in range(q)] for a in range(q)]
        h = [0]*(q*q)
        for x,y in zer:
            for z,w in one:
                h[tab[x][z]*q+tab[y][w]] += 1
        assert min(h) == max(h) == 1
        sh = plane_hist(zer | one, tab, q)
        print(kind,p,k,min(h),max(h),min(sh),max(sh))


def label_tests():
    print('CONES: p, X, truncated labels, cap, legal labelled subsets, largest size')
    for p,X in [(2,7),(2,9),(3,7)]:
        N = p
        while N*N < X+1:
            N *= p
        masks = {}
        for h in range(1,X+1):
            for label in range(N):
                mask = 0
                for gamma in range(N):
                    d = 1
                    while d*p <= N and (gamma-label) % (d*p) == 0:
                        d *= p
                    for z in range(h+1,min(X+1,h+d*d)+1):
                        mask |= 1 << (z*N+gamma)
                masks[h,label] = mask
        for cap in (1,2,3):
            def visit(h, levels, size):
                if h == X+1:
                    return 1,size
                count,best = visit(h+1,levels,size)
                for label in range(N):
                    mask = masks[h,label]
                    if mask & levels[-1]:
                        continue
                    nxt = [levels[0] | mask]
                    for j in range(1,cap):
                        nxt.append(levels[j] | (levels[j-1] & mask))
                    n,b = visit(h+1,nxt,size+1)
                    count,best = count+n,max(best,b)
                return count,best
            count,best = visit(1,[0]*cap,0)
            if cap == 1:
                assert best == 1 and count == 1+X*N
            print(p,X,N,cap,count,best)


def binary_linear():
    print('BINARY AFFINE: output bits, dimension, all spaces incl cosets, least ordinary peak')
    m,L = 3,6
    total = 0
    low = 1 << m
    for piv in combinations(range(L),m):
        free = [i for i in range(L) if i not in piv]
        slots = [(j,i) for j,t in enumerate(piv) for i in free if i>t]
        for seed in range(1 << len(slots)):
            rows = [1 << t for t in piv]
            for h,(j,i) in enumerate(slots):
                if seed >> h & 1:
                    rows[j] |= 1 << i
            words = [0]
            for row in rows:
                words += [x ^ row for x in words]
            covered = max(sum(x & ~v == 0 for x in words) for v in words)
            assert covered**8 >= 2**(11*m-5*L)
            for off in range(1 << len(free)):
                shift = sum(1 << i for j,i in enumerate(free) if off >> j & 1)
                peak = max(hist_integer([x ^ shift for x in words]))
                assert peak >= covered
                total += 1
                low = min(low,peak)
    assert total == 1395*8
    print(L,m,total,low)



def affine_pruning():
    """All 2-dimensional cosets in four bits, all nonempty prunings."""
    print('AFFINE PRUNING: size, selections incl cosets, least peak, least guaranteed from unchanged bits')
    best, guaranteed, counts = {}, {}, Counter()
    spaces = set()
    for a,b in combinations(range(1,16),2):
        spaces.add(tuple(sorted((0,a,b,a^b))))
    for words in sorted(spaces):
        offsets = {min(x^v for v in words) for x in range(16)}
        for off in offsets:
            for mask in range(1,16):
                subset = {off^x for i,x in enumerate(words) if mask >> i & 1}
                size = len(subset)
                counts[size] += 1
                peak = max(hist_integer(subset))
                certificate = 0
                for v in words:
                    same = Counter(x & ~v for x in subset if (x^v) in subset)
                    certificate = max(certificate, max(same.values(), default=0))
                assert certificate <= peak
                best[size] = min(best.get(size,peak),peak)
                guaranteed[size] = min(guaranteed.get(size,certificate),certificate)
    assert len(spaces) == 35 and sum(counts.values()) == 2100
    for size in sorted(counts):
        print(size,counts[size],best[size],guaranteed[size])


def exact_shells():
    """Sweep all integer times and residue labels, then check the specific large witnesses."""
    print('EXACT SHELLS: prime, packet size N, max over z=0..N^2 and all labels; leading digit 1, C=9')
    for p in (2,3):
        for e in (2,3,4):
            size = p**e
            cutoff = size**2
            # Exact digit at t needs labels modulo p^(t+1). Include every t
            # for which the lower age threshold can meet this time window.
            scales = []
            d = 1
            while d*d <= 9*cutoff:
                scales.append(d)
                d *= p
            mod = p*scales[-1]
            events = [Counter() for _ in range(mod)]
            for j in range(size):
                h = size*j
                for d in scales:
                    lo = h+(d*d+8)//9
                    hi = min(cutoff,h+9*d*d)
                    if lo > hi:
                        continue
                    for gamma in range((j+d) % (p*d),mod,p*d):
                        events[gamma][lo] += 1
                        events[gamma][hi+1] -= 1
            best = 0
            for changes in events:
                value = 0
                for z,change in sorted(changes.items()):
                    value += change
                    best = max(best,value)
                assert value == 0
            if size <= 9:
                direct = max(sum(any(d*d <= 9*(z-size*j) and z-size*j <= 9*d*d
                                     and (gamma-j-d) % (p*d) == 0 for d in scales)
                                 for j in range(size))
                             for z in range(cutoff+1) for gamma in range(mod))
                assert best == direct
            print(p,size,best)
    print('H7 raw arithmetic-grid witness: Mersenne exponent, e, joint exact integer pairs')
    for mersenne in (31,61,127,521):
        s = 2**mersenne-1
        e = 1
        while 30*3**(e+2) <= s:
            e += 2
        g = (e//4).bit_length()-1
        times = [e-2*2**(g-i) for i in range(g+1)]
        J = s//2
        def height(j):
            return s*s+2*s*j+(j*j % s)
        gamma = J-2*sum(3**t for t in times)
        # Every number used here has an exact integer value. Closeness of
        # P/Q to one is needed for the infinite rank matching, not for H7.
        Q = 3**(4*e+21)
        P = 1 << Q.bit_length()
        m = P*Q
        mod = 3**(times[-1]+1)
        beta = P*height(J)+(gamma-P*height(J)) % mod
        target = Q*beta
        for i in range(1,g+1):
            j = J-2*sum(3**t for t in times[:i])
            h = height(j)
            d = 3**times[i]
            shift = (j-P*h) % mod
            b = target-(m*h+Q*shift)
            qk = 3*Q*d
            Xk = (1 << qk.bit_length())*qk
            assert b % qk == qk//3
            assert Xk+qk//3 <= b < (2304+2)*Xk+qk//3
            assert target == (m*h+Q*shift)+b
        print(mersenne,e,g)


def pure_profiles():
    def micro(p):
        tab = {p*x+(a*x*x % p) for a in three_slopes(p) for x in range(p)}
        residues = {(n+shift) % (p*p) for n in tab for shift in (0,-p)}
        return residues, residues | {x+p*p for x in residues}

    print('PURE PROFILE: p, micro size, modular min/max, integer min on central interval, peak, width-p occupancy')
    for p in (11,13,17,23):
        residues,window = micro(p)
        m = 2*p*p
        modular = [0]*(p*p)
        for x in residues:
            for y in residues:
                modular[(x+y) % (p*p)] += 1
        hist = hist_integer(window)
        local = max(sum(x in window for x in range(left,left+p)) for left in range(m))
        central = min(hist[p*p:3*p*p])
        assert central >= 1 and max(hist) <= 576 and 1 <= min(modular) <= max(modular) <= 144
        assert local <= 12
        print(p,len(window),min(modular),max(modular),central,max(hist),local)
    p = 11
    m = 2*p*p
    _,window = micro(p)
    heights = (1,3,6)
    points = {m*h+c for h in heights for c in window}
    hist = hist_integer(points)
    intervals = {h+h2 for h in heights for h2 in heights}
    for h in intervals:
        assert min(hist[m*h+m//2:m*h+3*m//2]) > 0
    print('finite height lift: heights, points, central intervals, largest true peak', heights,len(points),len(intervals),max(hist))
    old = {m+x for x in window}
    p = 487
    m = 2*p*p
    assert max(old) < p
    _,window = micro(p)
    cross = mixed_array(old,{m+x for x in window})
    assert max(cross) <= 12
    print('past x current: old/current points, old width bound, true mixed peak',len(old),len(window),p,max(cross))


def walsh_check():
    print('WALSH: inputs, all spanning selections containing the basis (at most 2m forms), all nonempty prunings, identities')
    m = 3
    size = 1 << m
    base = [1,2,4]
    extra = [3,5,6,7]
    all_forms = [base+list(rest) for k in range(m+1) for rest in combinations(extra,k)]
    checked = 0
    for mask in range(1,1 << size):
        f = [bool(mask >> x & 1) for x in range(size)]
        delta = Fraction(sum(f),size)
        t = delta/4
        # Integer Walsh sums have normalization 1/size.
        fourier_sq = [sum((-1)**((x & chi).bit_count()) for x in range(size) if f[x])**2 for chi in range(size)]
        overlap = [sum(f[x] and f[x^v] for x in range(size)) for v in range(size)]
        weights = [((1+t)/2)**v.bit_count()*((1-t)/2)**(m-v.bit_count()) for v in range(size)]
        for forms in all_forms:
            moments = sum((2*sum((v & ell).bit_count() % 2 == 0 for ell in forms)-len(forms))
                          *overlap[v]*weights[v] for v in range(size))/size
            walsh = sum(fourier_sq[chi]*sum((-t)**(chi^ell).bit_count() for ell in forms) for chi in range(size))/(size*size)
            upper = -m*t*delta**2+len(forms)*t*t*delta+delta-delta**2
            assert moments == walsh and moments <= upper
            checked += 1
    assert checked == 3825
    print(m,len(all_forms),(1 << size)-1,checked)


def characteristic_carries():
    print('TORSION CARRIES: p, group size, bijections fixing 0, smallest max number of targets, smallest sum of target counts')
    for p,d in ((2,3),(3,2)):
        N = p**d
        table = [[integer([(a+b)%p for a,b in zip(digits(x,p,d),digits(y,p,d))],p)
                  for y in range(N)] for x in range(N)]
        count = 0
        best_max = N
        best_sum = 2*N*N
        for rest in permutations(range(1,N)):
            perm = (0,)+rest
            masks = [0]*(2*N-1)
            for x,a in enumerate(perm):
                for y in range(x+1):
                    masks[x+y] |= 1 << table[a][perm[y]]
            sizes = [w.bit_count() for w in masks]
            best_max = min(best_max,max(sizes))
            best_sum = min(best_sum,sum(sizes))
            count += 1
        assert best_sum**p >= N**(p+1)
        print(p,N,count,best_max,best_sum)


def exact_label_optimization():
    print('EXACT LABEL OPTIMUM: p, Sidon packet s, label modulus, rank peak, best certified lower/upper, visited, one assignment')
    for p in (2,3):
        for s in ((5,7,11,13,17,23,31) if p == 2 else (5,7,11,13,17,23)):
            if os.getloadavg()[0] > 18:
                raise SystemExit('Load exceeds 18; stop the label search.')
            N = p
            while N < s:
                N *= p
            C = p*p
            heights = [2*s*j+(j*j % s) for j in range(s)]
            end = max(heights)+C*(N//p)**2
            width = end+1
            mods = [[None]*N for _ in range(N)]
            for x in range(N):
                for y in range(N):
                    if x != y:
                        d = 1
                        while (x-y) % (d*p) == 0:
                            d *= p
                        mods[x][y] = (d,((x-y)//d) % p)
            table = []
            for h in heights:
                row = []
                for y in range(N):
                    bits = 0
                    for gamma in range(N):
                        if y == gamma:
                            lo,hi = h+(N*N+C-1)//C,end
                        else:
                            d,lead = mods[gamma][y]
                            if lead != 1:
                                continue
                            lo,hi = h+(d*d+C-1)//C,min(end,h+C*d*d)
                        if hi >= lo:
                            bits |= ((1 << (hi-lo+1))-1) << (width*gamma+lo)
                    row.append(bits)
                table.append(row)

            def insert(levels,mask):
                result = levels.copy()
                carry = mask
                for i,level in enumerate(levels):
                    result[i] = level | carry
                    carry &= level
                    if not carry:
                        return result
                if carry:
                    result.append(carry)
                return result

            rank = []
            for j,row in enumerate(table):
                rank = insert(rank,row[j])
            rank_peak = len(rank)
            best = tuple(range(s))
            low,high,visits = 1,rank_peak,0
            # Each rejected threshold is exhaustive unless the node budget is hit.
            # Distinct first nonzero digits are preserved by independent cyclic
            # rotations of the children at any node of the p-adic label tree.
            for cap in range(1,rank_peak):
                nodes = 0
                def choose(labels,levels):
                    nonlocal nodes
                    nodes += 1
                    if nodes > 100000:
                        raise StopIteration
                    if len(labels) == s:
                        return tuple(labels)
                    seen = set()
                    row = table[len(labels)]
                    for y in range(N):
                        if y in labels:
                            continue
                        key = tuple(mods[y][old] for old in labels)
                        if key in seen:
                            continue
                        seen.add(key)
                        if len(levels) == cap and levels[-1] & row[y]:
                            continue
                        found = choose(labels+[y],insert(levels,row[y]))
                        if found is not None:
                            return found
                    return None
                try:
                    found = choose([],[])
                except StopIteration:
                    visits += nodes
                    break
                visits += nodes
                if found is None:
                    low = cap+1
                else:
                    high,best = cap,found
                    break
            if low < high:
                # A second order chooses the height with the fewest currently
                # legal residue classes. This is also a certificate search.
                cap = low
                nodes = 0
                def constrained(assign,remaining,levels):
                    nonlocal nodes
                    nodes += 1
                    if nodes % 2048 == 0 and os.getloadavg()[0] > 18:
                        raise SystemExit('Load exceeds 18; stop the label search.')
                    if nodes > 8000:
                        raise StopIteration
                    if not remaining:
                        return tuple(assign[i] for i in range(s))
                    seen = set()
                    reps = []
                    for y in range(N):
                        if y in assign.values():
                            continue
                        key = tuple(mods[y][old] for old in assign.values())
                        if key not in seen:
                            reps.append(y)
                            seen.add(key)
                    saturated = levels[cap-1] if len(levels) >= cap else 0
                    options = {j:[y for y in reps if not (table[j][y] & saturated)] for j in remaining}
                    j = min(remaining,key=lambda j:(len(options[j]),-min((abs(j-x) for x in assign),default=0),j))
                    near = levels[cap-2] if cap >= 2 and len(levels) >= cap-1 else 0
                    for y in sorted(options[j],key=lambda y:(table[j][y] & near).bit_count()):
                        assign[j] = y
                        found = constrained(assign,remaining-{j},insert(levels,table[j][y]))
                        del assign[j]
                        if found is not None:
                            return found
                    return None
                try:
                    found = constrained({},set(range(s)),[])
                    if found is None:
                        low = cap+1
                    else:
                        high,best = cap,found
                except StopIteration:
                    pass
                visits += nodes
            assert low <= high
            confirm = []
            for j,y in enumerate(best):
                confirm = insert(confirm,table[j][y])
            assert len(confirm) == high
            print(p,s,N,rank_peak,low,high,visits,best)


def complement_counts():
    print('BINARY RAW SUMS: length, exact largest number of raw digit vectors with prescribed residue, Fibonacci')
    f0,f1 = 1,1
    for e in range(1,11):
        f0,f1 = f1,f0+f1
        size = 2**e
        counts = Counter(integer(word,2) % size for word in product(range(3),repeat=e))
        assert max(counts.values()) == f1
        print(e,max(counts.values()),f1)
    print('AFFINE LOCAL GRAPHS: p, e, half-density prunings over all integer slopes/offsets, least integer peak')
    for p,e in ((2,3),(3,2)):
        size = p**e
        count,best = 0,size
        for a in range(size):
            for b in range(size):
                points = [interleave(z,(a*z+b) % size,p,e) for z in range(size)]
                for subset in combinations(points,(size+1)//2):
                    best = min(best,max(hist_integer(subset)))
                    count += 1
        print(p,e,count,best)


def fold_partitions():
    print('FINITE SIGNED UNFOLDING: output size, exact minimum translations, visited, group sizes, signed Sidon check')
    sets = ((0,1,3,8,12,18),
            (0,2,4,8,11,16,26,36),
            (0,2,6,10,14,17,22,25,30,35,53,59,72,74,93,100,109,120,135,158,175,189,212,213,243,277,279,313),
            (0,2,6,10,14,17,21,24,26,35,48,64,66,89,92,98,119,125,145,150,180,189,219,225,256,275,292,326,341,372,377))
    for points in sets:
        nodes = 0
        def partition(i,groups,used,cap):
            nonlocal nodes
            nodes += 1
            if nodes % 16384 == 0 and os.getloadavg()[0] > 18:
                raise SystemExit('Load exceeds 18; stop the partition search.')
            if i == len(points):
                return groups
            x = points[i]
            for j in range(min(len(groups)+1,cap)):
                group = groups[j] if j < len(groups) else ()
                new = sum(1 << (x-y) for y in group)
                if new & used:
                    continue
                expanded = groups[:j]+[group+(x,)]+groups[j+1:]
                result = partition(i+1,expanded,used|new,cap)
                if result:
                    return result
            return None
        for cap in range(1,len(points)+1):
            groups = partition(0,[],0,cap)
            if groups:
                break
        reserved = {y-x for group in groups for x,y in combinations(group,2)}
        assert len(reserved) == sum(len(group)*(len(group)-1)//2 for group in groups)
        origin = []
        for group in groups:
            shift = 8*(max(origin,default=0)+points[-1]+1)
            origin.extend(x+shift for x in group)
        sums = {a+b for a,b in combinations_with_replacement(origin,2)}
        assert len(sums) == len(points)*(len(points)+1)//2
        print(len(points),cap,nodes,[len(group) for group in groups],len(sums))

def programmed_profile():
    # These finite even/odd digit templates have unique mixed sums. The
    # infinite rank estimate in Proposition R uses its balanced Howe pair.
    def template(modulus):
        even = {0}
        place = 1
        while place < modulus:
            even |= {x+place for x in even}
            place *= 4
        assert place == modulus
        odd = {2*x for x in even}
        assert {x+y for x in even for y in odd} == set(range(modulus))
        return even, odd

    def tagged(points, shift, tags):
        return {4*(x+shift)+tag for x in points for tag in tags}

    A, B = set(), set()
    tiles = 0
    previous_end = 0
    print('PROGRAMMED PROFILE: M, end height, template points, tested interval, holes, true mixed peak')
    heights = {0, 1, 2, 4, 5, 8, 10}
    for bridge, start, M, T, bridge_size in ((1,4,64,5,64), (98,360,4096,10,1024)):
        u, v = template(M)
        u0, v0 = template(bridge_size)
        active = {h for h in heights if h <= T}
        assert set(range(T+1)) <= {h+j for h in active for j in active}
        for h in active:
            a = tagged(u, start+h*M, (0,1))
            b = tagged(v, start+h*M, (0,2))
            assert A.isdisjoint(a) and B.isdisjoint(b)
            A.update(a)
            B.update(b)
        a = tagged(u0, bridge, (2,3))
        b = tagged(v0, bridge, (1,3))
        assert A.isdisjoint(a) and B.isdisjoint(b)
        A.update(a)
        B.update(b)
        tiles += len(active)+1
        hist = [0]*(max(A)+max(B)+1)
        for x in A:
            for y in B:
                hist[x+y] += 1
        first = 11
        end = 4*(2*start+(T+1)*M)
        assert not previous_end or 8*bridge+3 < previous_end
        previous_end = end
        assert len(hist) >= end and min(hist[first:end]) > 0
        assert max(hist) <= 4*tiles*tiles
        if M == 4096:
            for h in range(1,T+1):
                expected = 2*len(u) if h in active else 0
                assert sum(4*M*h <= x < 4*M*(h+1) for x in A) == expected
                assert sum(4*M*h <= x < 4*M*(h+1) for x in B) == expected
        print(M,T,len(u),first,end-1,0,max(hist))


def compact_four_colour():
    q = 8
    sides = [{(): 0} for _ in range(4)]
    modulus = 1
    print('FOUR COLOURS: depth, P/Q sizes, mixed min/max, cyclic P/Q peaks')
    for j,free in enumerate((0,1,2,3,0)):
        nxt = []
        for colour,old in enumerate(sides):
            new = {}
            for word,value in old.items():
                if colour == free:
                    for x in range(q):
                        new[word+(x,)] = value+modulus*x
                    continue
                digit = (1+j+colour+sum(word)) % q
                for reservation, tested, partner in ((2,0,1),(4,2,3)):
                    if reservation == j:
                        if tested == colour:
                            digit = 2 if word[0] == 1 else 0
                        elif partner == colour:
                            digit = 0
                new[word] = value+modulus*digit
            nxt.append(new)
        sides = nxt
        modulus *= q
        def grid(left,right):
            return {(x+y) % modulus for x in sides[left].values() for y in sides[right].values()}
        P,Q = grid(0,1),grid(2,3)
        mixed = Counter((x+y) % modulus for x in P for y in Q)
        assert len(mixed) == modulus and min(mixed.values()) == max(mixed.values()) == 1
        peaks = [max(Counter((x+y) % modulus for x in X for y in X).values()) for X in (P,Q)]
        print(j+1,len(P),len(Q),min(mixed.values()),max(mixed.values()),*peaks)
        if j in (2,4):
            tested,partner = (0,1) if j == 2 else (2,3)
            higher = modulus//q
            by_first = {x: [v for w,v in sides[tested].items() if w[0] == x] for x in (0,1,2)}
            def possible(i,k):
                return {((x+y+a+b)//higher) % q for x in by_first[i] for y in by_first[k]
                        for a in sides[partner].values() for b in sides[partner].values()}
            a, b = possible(0,2), possible(1,1)
            assert a.isdisjoint(b)
            print('reserved comparison, raw output digits',sorted(a),sorted(b))


def jointly_pruned_grid(prime=5, start=0):
    # A phase removes a paired row on both sides. Each retained stage
    # must still cover every integer of its prescribed central interval.
    stages = scaffold_stages(1, 20)
    choices = []
    for X,p,_,aa,bb in stages:
        stage_choices = []
        for phase in range(-1,8):
            pairs = [(a,b) for a,b in zip(aa,bb) if (b//p) % 8 != phase]
            a,b = zip(*pairs)
            hist = mixed_array(a,b)
            if len(hist) > 20*X and min(hist[16*X:20*X+1]) > 0:
                stage_choices.append((phase,a,b))
        choices.append(stage_choices)
    D = [prime*prime+2*prime*j+(j*j % prime) for j in range(start,start+5)]
    best = {}
    tested = Counter()
    for mask in range(1 << len(D)):
        larger_a, larger_b = [], []
        for j,h in enumerate(D):
            offset = mask >> j & 1
            for x in (0,1):
                a = 12*h+4*x+3*offset
                b = 12*h+3*(4*x//3)+4*offset
                assert a//12 == b//12 == h and abs(a-b) <= 1
                larger_a.append(a)
                larger_b.append(b)
        own_peak = max(mixed_array(larger_a,larger_b))
        totals = []
        for available in choices:
            group = []
            for phase,a,b in available:
                # On residue 2 after the tags in (H4), both cross types
                # occur at the same raw sum. Other residues have only one.
                cross = Counter(x+y for x in larger_a for y in b)
                cross.update(x+y for x in a for y in larger_b)
                group.append((phase,cross,len(a)))
            totals.append(group)
        for f,left,nleft in totals[0]:
            for g,right,nright in totals[1]:
                peak = max(own_peak,max(right.values()),max(v+right[k] for k,v in left.items()))
                for allow_phases in (False,True):
                    for allow_shifts in (False,True):
                        if (not allow_phases and (f>=0 or g>=0)) or (not allow_shifts and mask):
                            continue
                        key = allow_phases,allow_shifts
                        value = (peak,-nleft-nright,mask,f,g,nleft,nright)
                        tested[key] += 1
                        if key not in best or value < best[key]:
                            best[key] = value
    print('JOINT TRUE SEAMS: legal stage choices, heights',*(len(x) for x in choices),D)
    print('phase choice, height shifts, exhaustive cases, least peak with an extra point, mask, phases, retained pairs')
    for key in sorted(best):
        peak,_,mask,f,g,nleft,nright = best[key]
        raw_rows = [next((a,b) for phase,a,b in menu if phase == d)
                    for menu,d in zip(choices,(f,g))]
        base_a = [4*x+t for a,b in raw_rows for x in a for t in (0,1)]
        base_b = [4*y+t for a,b in raw_rows for y in b for t in (0,2)]
        X = [4*(12*h+4*x+3*(mask >> j & 1))+2 for j,h in enumerate(D) for x in (0,1)]
        Y = [4*(12*h+3*(4*x//3)+4*(mask >> j & 1))+1 for j,h in enumerate(D) for x in (0,1)]
        direct = Counter(x+y for x in X for y in Y+base_b)
        direct.update(x+y for x in base_a for y in Y)
        assert max(direct.values()) == peak
        print(*key,tested[key],peak,mask,f,g,nleft,nright)


def joint_grid_tests():
    for prime in (5,7,11,13,17,19,23):
        for start in sorted({0,prime-5}):
            jointly_pruned_grid(prime,start)
    # Independent count at the actual tagged targets for all 2592 choices
    # in the five-height example highlighted in the report.
    stages = scaffold_stages(1,20)
    phases = range(-1,8)
    rows = []
    for _,p,_,a,b in stages:
        rows.append([
            [(x,y) for x,y in zip(a,b) if (y//p) % 8 != phase]
            for phase in phases
        ])
    best = [100]*4
    D = (121,144,169,196,214)
    for mask in range(32):
        shifts = [(mask >> j) & 1 for j in range(5)]
        new_a = [4*(12*h+4*x+3*t)+2 for h,t in zip(D,shifts) for x in (0,1)]
        new_b = [4*(12*h+3*x+4*t)+1 for h,t in zip(D,shifts) for x in (0,1)]
        own = Counter(a+b for a in new_a for b in new_b)
        tagged = []
        for family in rows:
            counters = []
            for pairs in family:
                count = Counter(4*x+y+c for x,_ in pairs for y in new_b for c in (0,1))
                count.update(a+4*y+c for a in new_a for _,y in pairs for c in (0,2))
                counters.append(count)
            tagged.append(counters)
        for i,left in enumerate(tagged[0]):
            for j,right in enumerate(tagged[1]):
                local = max((own+left+right).values())
                best[3] = min(best[3],local)
                if i == j == 0:
                    best[1] = min(best[1],local)
                if mask == 0:
                    best[2] = min(best[2],local)
                    if i == j == 0:
                        best[0] = local
    assert best == [5,5,5,4]
    print('DIRECT TAGGED SUMS: 2592 independent histograms, fixed/shifts/phases/joint',*best)


def main():
    for run in (curve_tests, digit_tests, fold_tests, height_tests, threshold_tests, howe_sample, weighted_digits, coherent_models, protected_digits, profile_test, positive_tower, transverse_test, label_tests, binary_linear, affine_pruning, exact_shells, pure_profiles, walsh_check, characteristic_carries, exact_label_optimization, complement_counts, fold_partitions, programmed_profile, compact_four_colour, joint_grid_tests):
        if os.getloadavg()[0] > 18:
            raise SystemExit('Load exceeds 18; resume experiments when load falls.')
        run()


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--height-nodes':
        if os.getloadavg()[0] > 18:
            raise SystemExit('Load exceeds 18; stop the search.')
        print('cap, visited, first gap, witness; bounded DFS, not an upper bound')
        print(4, *adjacent_search(4, node_limit=int(sys.argv[2])))
    elif len(sys.argv) == 1:
        main()
    else:
        raise SystemExit('Usage: python3 -B check_models.py [--height-nodes COUNT]')
