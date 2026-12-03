"""Finite realizations of two real moves on a multiplicative Costas graph."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import prod
from random import Random


CENTERS = (5642, 6137, 7036, 7841, 4358, 3863, 2964, 2159,
           10182, 10677, 11358, 11853, 6271, 8269, 5850, 8690,
           7467, 8249, 6732, 8984)
MOVE_CENTERS = (4540, 5716)


class BinaryField:
    """Nonzero elements stored as exponents. Polynomial coordinates for addition."""
    def __init__(self, degree):
        size = 1 << degree
        self.m = size - 1
        for modulus in range(size + 1, 2 * size, 2):
            powers = []
            value = 1
            while True:
                powers.append(value)
                value <<= 1
                if value >= size:
                    value ^= modulus
                if value == 1:
                    break
            if len(powers) == self.m:
                break
        self.powers = powers
        self.logs = {value: i for i, value in enumerate(powers)}
        assert len(self.logs) == self.m
        self.modulus = modulus

    def add(self, a, b):
        return self.logs[self.powers[a % self.m] ^ self.powers[b % self.m]]


class Stage:
    def __init__(self, k, shared_one=False):
        self.shared_one = shared_one
        self.last = 2 if shared_one else 1
        self.centers = list(CENTERS)
        self.centers[11] = CENTERS[self.last] + MOVE_CENTERS[1]
        self.q = 1 << k
        self.field = BinaryField(2*k)
        self.m = self.field.m
        self.W = 32*self.m
        self.rng = Random(1300 + k)
        self.trace_one = [a for a in range(self.m) if self.trace(a) == 0]
        assert len(self.trace_one) == self.q
        self.products = {}
        for a,b in combinations_with_replacement(self.trace_one, 2):
            key = (a+b) % self.m
            assert key not in self.products
            self.products[key] = (a,b)

    def trace(self, a):
        """Log of relative trace, or None at trace zero."""
        f = self.field
        return f.logs.get(f.powers[a % self.m] ^ f.powers[(a*self.q) % self.m])

    def intersection(self, d, first, second):
        """Solve Tr(x)=first and Tr(u*x)=second, in log notation."""
        denominator = self.trace(d)
        if denominator is None:
            return None
        a = self.field.add(second, self.q*d+first)
        return (a-denominator) % self.m

    def labels(self):
        """Choose compatible nonzero line levels, then keep them across the search."""
        rng, m = self.rng, self.m
        while True:
            u, t = rng.randrange(1,m), rng.randrange(m)
            v = rng.randrange(1,m) if self.shared_one else self.field.add(0,u)
            roots = [rng.randrange(m) for _ in range(4)]
            data = roots + [t-r for r in roots]
            data.extend((roots[0]+u,roots[1]+u,roots[0]+v,roots[self.last]+v))
            for d in (u,u,v,v):
                a = rng.randrange(m)
                data.extend((a,t+d-a))
            levels = [self.trace(a) for a in data]
            if None not in levels and len({a % (self.q+1) for a in data}) == 20:
                return levels

    def records(self):
        levels, m, rng = self.labels(), self.m, self.rng
        moves = [d for d in range(1,m) if self.trace(d) is not None]
        rng.shuffle(moves)
        for d in moves:
            y = self.intersection(d, levels[0], levels[8])
            z = self.intersection(d, levels[1], levels[9])
            if self.trace(y-z) is None:
                continue
            # x=t/y, (y/z)*x=t/z. All lowercase numerical values here are logs.
            x = self.intersection(y-z, levels[4], levels[5])
            t = (x+y) % m
            offsets = [y,z,None,None,t-y,t-z,None,None,y+d,z+d,None,None] + [None]*8
            def factor_pair(i,j,target):
                pair = self.products.get((target-levels[i]-levels[j]) % m)
                if pair is None:
                    return False
                a = (rng.choice(pair) + levels[i]) % m
                offsets[i], offsets[j] = a, target-a
                return True
            if not factor_pair(2,6,t) or not factor_pair(3,7,t):
                continue
            last = offsets[self.last]
            if self.shared_one:
                if self.trace(last-y) is None:
                    continue
                e = (self.intersection(last-y,levels[10],levels[11])-y) % m
            else:
                e = self.field.add(0,d)
            offsets[10], offsets[11] = y+e, last+e
            equations = ((12,13,t+d), (14,15,t+d), (16,17,t+e), (18,19,t+e))
            if not all(factor_pair(i,j,target) for i,j,target in equations):
                continue
            if len({a % (self.q+1) for a in offsets}) == 20:
                assert [self.trace(a) for a in offsets] == levels
                points = tuple(c*self.W+a for c,a in zip(self.centers, offsets))
                yield (10000*self.W+t,4540*self.W+d,5716*self.W+e,points)

    @staticmethod
    def correct_moves(record, points):
        t,d,e,row = record
        all_moves = Counter(v-y for y in row[:4] for v in points if v>y)
        return {h:c for h,c in all_moves.items() if c>=2} == {d:2,e:2}

    def run(self):
        colors, points, records = {}, set(), []
        total = 0
        for rec in self.records():
            total += 1
            row = rec[3]
            if any(colors.get(a % (self.q+1), (i,a)) != (i,a) for i,a in enumerate(row)):
                continue
            trial = points.union(row)
            if not all(self.correct_moves(r, trial) for r in [rec]+records):
                continue
            records.append(rec)
            points = trial
            colors.update({a % (self.q+1):(i,a) for i,a in enumerate(row)})
        assert records
        sums = defaultdict(list)
        differences = Counter()
        for a,b in combinations_with_replacement(sorted(points),2):
            sums[a+b].append((a,b))
            if a<b:
                differences[b-a] += 1
        max_r = max(sum(1+(x!=y) for x,y in pairs) for pairs in sums.values())
        assert max_r == 8
        bands = [{r[3][i] for r in records} for i in range(20)]
        choices = prod(map(len,bands[:4]))
        for t,d,e,row in records:
            L = t//2+1
            assert set(sums[t]) == {tuple(sorted((a,t-a))) for a in row[:4]}
            for h,second in ((d,1),(e,self.last)):
                pairs = sums[t+h]
                assert 2*L <= t+h < 4*L and len(pairs) == 4
                assert sum(a>=L for a,b in pairs) == 2
                assert {(a,b) for a,b in pairs if a<L} == {(t-y,y+h) for y in (row[0],row[second])}
            if not self.shared_one:
                assert self.field.add(0,d) == e % self.m
                signs = [1-2*(a & 1) for a in self.field.powers]
                assert all(a*signs[(i+d) % self.m]*signs[(i+e) % self.m] == 1
                           for i,a in enumerate(signs))
            # Direct verification of each possible row, maximizing mixed use over
            # all choices independently from the four bands.
            high = {p for p in points if L<=p<4*L}
            mixed = Counter()
            for band in bands[:4]:
                mixed.update({t+v-y for v in high for y in band if 2*L<=t+v-y<4*L})
            for n,count in mixed.items():
                assert count+sum(a>=L and a<b for a,b in sums.get(n,())) <= 4
        T = {t for t,d,e,row in records}
        F1 = {t+d for t,d,e,row in records}
        F2 = {t+e for t,d,e,row in records}
        transfer = sum(s+d in F1 and s+e in F2 for s in T for _,d,e,_ in records)
        assert len(T) == len(records)
        coords = [(self.field.powers[d % self.m],self.field.powers[e % self.m])
                  for t,d,e,row in records]
        assert len({u for u,v in coords}) == len(coords)
        max_line = 1
        for u,v in coords:
            slopes = Counter()
            for a,b in coords:
                if a != u:
                    slope = None if b == v else (self.field.logs[b^v]-self.field.logs[a^u]) % self.m
                    slopes[slope] += 1
            max_line = max(max_line,1+max(slopes.values(),default=0))
        print(f'shared_roots={1 if self.shared_one else 2} q={self.q} m={self.m} modulus={self.field.modulus} '
              f'candidate_records={total} retained={len(records)} points={len(points)} '
              f'max_r={max_r} max_positive_difference={max(differences.values())} '
              f'max_on_affine_line={max_line} alternatives_per_target_at_least={choices} marked_transfers={transfer}/{len(T)**2}')


def centers(table):
    all_sums = Counter(a+b for a,b in combinations_with_replacement(table,2))
    high = [a for a in table if a>=5000]
    high_sums = Counter(a+b for a,b in combinations_with_replacement(high,2))
    moves = Counter(b-a for a in table[:4] for b in high if b>=a)
    assert max(all_sums.values()) == 4 and min(abs(a-s) for a in table for s in all_sums) == 26
    assert max(moves[d]+high_sums[10000+d] for d in moves) == 4
    print('center sums with multiplicity >1:', sorted((x,n) for x,n in all_sums.items() if n>1))
    print('center moves with multiplicity >1:', sorted((x,n) for x,n in moves.items() if n>1))


if __name__ == '__main__':
    for shared_one in (False,True):
        table = list(CENTERS)
        table[11] = 12752 if shared_one else 11853
        centers(table)
        for k in (6,7,8,9):
            Stage(k,shared_one).run()
