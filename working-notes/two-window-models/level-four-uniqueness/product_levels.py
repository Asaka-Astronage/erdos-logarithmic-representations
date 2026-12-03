"""Cross-check trace-product splitting against explicit unordered factorization."""
from collections import Counter
from itertools import combinations_with_replacement
from random import Random
from geometry import BinaryField


def run(k):
    q = 2**k
    f = BinaryField(2*k)
    m = f.m
    def mul(a,b):
        return f.powers[(f.logs[a]+f.logs[b]) % m] if a and b else 0
    def div(a,b):
        return mul(a, f.powers[-f.logs[b] % m])
    def trace(a):
        return a ^ f.powers[q*f.logs[a]%m] if a else 0
    def binarytrace(a):
        t = 0
        for _ in range(k):
            t ^= a
            a = mul(a,a)
        assert t in (0,1)
        return t
    line = [z for z in f.powers if trace(z)==1]
    theta = line[0]
    nu = mul(theta,theta)^theta
    scalars = [0]+[z for z in f.powers if trace(z)==0]
    levels = Random(14).sample(scalars[1:],5)
    products = {(f.logs[a]+f.logs[b]) % m:(a,b)
                for a,b in combinations_with_replacement(line,2)}
    rank_hist, patterns = Counter(), Counter()
    for s in scalars:
        if s in levels:
            continue
        coeff = [div(a,mul(s^a,s^a)) for a in levels]
        span = {0}
        for b in coeff:
            span |= {v^b for v in span}
        rank = len(span).bit_length()-1
        rank_hist[rank] += 1
        counts = Counter()
        for t in scalars:
            z = mul(theta,s) ^ t
            if z==0:
                # The five quadratics all fail to split for z=0 (Norm theta).
                assert all(binarytrace(div(mul(mul(h,h),nu),mul(s^h,s^h))) for h in levels)
            halves = [binarytrace(div(mul(h,t)^mul(mul(h,h),nu),mul(s^h,s^h)))==0
                      for h in levels]
            factors = [products.get((f.logs[z]-f.logs[h])%m) if z else None for h in levels]
            assert halves == [p is not None for p in factors]
            directions = [r for pair in factors if pair is not None for r in pair]
            assert len(directions) == len(set(directions))
            counts[sum(int(bit)<<i for i,bit in enumerate(halves))] += 1
        assert set(counts.values()) == {q//2**rank}
        patterns.update(counts)
    print(f'q={q} regular_slices_rank_counts={sorted(rank_hist.items())} '
          f'all_five_split={patterns[31]} pattern_range={min(patterns.values())},{max(patterns.values())}')


if __name__ == '__main__':
    for degree in (5,6,7,8):
        run(degree)
