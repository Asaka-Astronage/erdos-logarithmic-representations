"""Exact finite checks for the fifth ET report. Python 3.10+, standard library."""
from collections import Counter, defaultdict
from itertools import combinations


def pair_counts(points):
    return Counter(a + b for a, b in combinations(points, 2))


def matchings(vertices):
    """All partial matchings, used as deleted edges (maximum degree at most one)."""
    if not vertices:
        yield ()
        return
    first, rest = vertices[0], vertices[1:]
    yield from matchings(rest)
    for i, other in enumerate(rest):
        for remaining in matchings(rest[:i] + rest[i+1:]):
            yield ((first, other),) + remaining


def clique_invariants(b, edges):
    """Test injectivity of sums on the actual cliques of each given size."""
    for k in (1, 2, 3, 4):
        counts = Counter(sum(c) for c in combinations(b, k)
                         if all(e in edges for e in combinations(c, 2)))
        if max(counts.values(), default=0) > 1:
            return False
    return True


def signed_fibres(edges):
    """Fixed differences of disjoint edges; includes both orientations."""
    fibres = Counter()
    for first, second in combinations(edges, 2):
        if set(first).isdisjoint(second):
            d = sum(first) - sum(second)
            fibres[d] += 1
            fibres[-d] += 1
    return fibres


def census():
    for s in (4, 5, 6, 7):
        count = Counter()
        for b in combinations(range(10), s):
            complete = set(combinations(b, 2))
            for deleted in matchings(b):
                count['total'] += 1
                edges = complete.difference(deleted)
                labels = {sum(e) for e in edges}
                u = pair_counts(labels)
                if max(u.values(), default=0) > 4:
                    continue
                count['cap'] += 1
                if len(labels) < len(edges):
                    count['collision'] += 1
                    continue
                count['inject'] += 1
                # Two cliques on four vertices of equal sum would give six distinct pairs.
                four = [sum(t) for t in combinations(b, 4)
                        if all(e in edges for e in combinations(t, 2))]
                assert len(set(four)) == len(four)
                if clique_invariants(b, edges):
                    count['rigid'] += 1
                    fibre = max(signed_fibres(edges).values(), default=0)
                    count['largest_fibre'] = max(count['largest_fibre'], fibre)
        print('census', s, *(count[k] for k in
              ('total', 'cap', 'collision', 'inject', 'rigid', 'largest_fibre')))


def coarse_basis(p):
    radix = 4*p
    return [sum(pow(i, j, p)*radix**(4-j) for j in range(1, 5))
            for i in range(p)]


def tagged_models():
    for p in (5, 11, 19, 31):
        coarse = coarse_basis(p)
        for mode in ('complete', 'delete_six', 'restore_one'):
            special = tuple(range(3 if mode == 'complete' else 4))
            regular = tuple(16*b for b in coarse[1:])
            vertices = special + regular
            edges = [e for e in combinations(vertices, 2)
                     if mode == 'complete' or e[1] >= 4 or
                     (mode == 'restore_one' and e == (0, 3))]
            labels = sorted({sum(e) for e in edges})
            u = pair_counts(labels)
            hist = Counter(u.values())
            cap = max(hist)
            assert cap == (5 if mode == 'restore_one' else 4)
            if mode != 'restore_one':
                assert len(labels) == len(edges)
                assert clique_invariants(vertices, set(edges))
            else:
                # Labels from the missing alternative 1+2 and the restored 0+3 coincide.
                n = 3 + regular[0] + regular[1]
                assert u[n] == 5
            d = Counter(y-x for x, y in combinations(labels, 2))
            print('tagged', p, mode, len(labels), cap,
                  *(hist[t] for t in range(1, 6)), 'diff1', d[1])


def window_checks():
    """Independent exhaustive high bands with an AP low part; verify a matching bound."""
    for L, q, m in ((12, 1, 4), (15, 2, 4), (16, 2, 4)):
        x = tuple(q*j for j in range(m))
        assert 2*x[-1] < L
        results = Counter()
        best = None
        witness = None
        for mask in range(1 << L):
            y = tuple(L+i for i in range(L) if (mask >> i) & 1)
            sums = pair_counts(x+y)
            if any(n >= L and count > 4 for n, count in sums.items()):
                continue
            results['valid'] += 1
            bad = sum(sums[n] not in (1, 4) for n in range(L, 2*L))
            w = 1
            allowed = {q*k for k in (1, m-1, m, m+1)}
            short_edges = [(a,b) for a,b in combinations(y, 2) if b-a in allowed]
            degrees = Counter(v for edge in short_edges for v in edge)
            top = max(degrees.values(), default=0)
            results['degree'] = max(results['degree'], top)
            assert top <= 16
            vertices_used = set()
            for a,b in short_edges:
                if a not in vertices_used and b not in vertices_used:
                    vertices_used.update((a,b))
            matching = len(vertices_used)//2
            assert len(short_edges) <= 31*matching
            inside = sum(L+w*q <= v < 2*L-w*q for v in y)
            assert w*inside <= 2*bad + 2*w*len(short_edges)
            isolated_inside = [v for v in y if L+w*q <= v < 2*L-w*q and not degrees[v]]
            assert w*len(isolated_inside) <= 2*bad
            # Reflect an internal edge through a target. The partner has the same gap.
            reflected = {a+b for a,b in short_edges}
            by_gap = defaultdict(list)
            for a,b in short_edges:
                by_gap[b-a].append((a,b))
            for group in by_gap.values():
                reflected.update(a+d for (a,b),(c,d) in combinations(group,2))
            # A nontrivial small-window sample for the (unrestricted) sharing question.
            if bad > L//4 or not short_edges:
                continue
            yy = pair_counts(y)
            hot = {a for a,b in combinations(y,2) if 2*L <= a+b < 3*L and yy[a+b] >= 3}
            hot.update(b for a,b in combinations(y,2) if 2*L <= a+b < 3*L and yy[a+b] >= 3)
            if not hot:
                continue
            results['tested'] += 1
            for n in {a+b for a,b in combinations(y,2) if 2*L <= a+b < 3*L and yy[a+b] >= 3}:
                fibre = {v for v in y if n-v in y and 2*v != n}
                if all(degrees[v] > 0 for v in fibre):
                    results['all_marked_targets'] += 1
                if any(a in fibre and b in fibre for a,b in short_edges):
                    assert n in reflected
                    results['internal_targets'] += 1
                results['triple_targets'] += 1
            common = len(set(degrees).intersection(hot))
            key = (common, -matching)
            if best is None or key < best:
                best, witness = key, y
        print('windows', L, q, m, dict(results), 'min_common', best, witness)


if __name__ == '__main__':
    census()
    tagged_models()
    window_checks()
