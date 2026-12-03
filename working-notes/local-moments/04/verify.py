"""Independent exact checks. Run without -O. Only Python's standard library is used."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent


def read(name):
    return json.loads((ROOT / name).read_text())


def profile(n):
    c = [Q(comb(2*i, i), 4**i) for i in range(n//2 + 1)]
    coeff = (41, 19, 11, 5, 24)
    return [c[j//2] if j % 2 == 0 else sum(
        Q(a, 100)*c[j//2-i] for i, a in enumerate(coeff) if i <= j//2
    ) for j in range(n+1)]


def moments(law, n, targets, lower, modulus=None):
    """Masks use the actual labels, bit 0 is the root. No LP or matching code."""
    assert law and all(type(w) is int and w > 0 for _, w in law)
    total = sum(w for _, w in law)
    sums = defaultdict(int)
    for mask, w in law:
        assert mask & 1 and 0 < mask < 1 << (n+1)
        A = [i for i in range(n+1) if mask >> i & 1]
        counts = defaultdict(int)
        for i in A:
            for j in A:
                t = i+j if modulus is None else (i+j) % modulus
                counts[t] += 1
        assert all(int(t >= lower) <= counts[t] <= 3 for t in targets)
        for i in A[1:]:
            sums[i, i] += w
        for pair in combinations(A[1:], 2):
            sums[pair] += w
    return {(i, j): Q(sums[i, j], total) for j in range(1, n+1) for i in range(1, j+1)}


def prefix(data, n):
    return [(2*mask+1, w) for mask, w in data[str(n)]]


def finite():
    data = read('finite_0_9.json')
    assert set(map(int, data)) == set(range(1, 25))
    p = profile(24)
    for n in range(1, 25):
        got = moments(prefix(data, n), n, [n], 9)
        assert all(x == (p[i] if i == j else p[i]*p[j]) for (i, j), x in got.items())
    print('M=9 finite laws:', len(data), 'targets,', sum(map(len, data.values())), 'atoms')


def matching():
    p = profile(190)
    # Direct convolution in the integer variable, independently of numerator calculations.
    for n in range(18, len(p)):
        assert sum(p[i]*p[n-i] for i in range(n+1)) == 2
    assert all(0 < x <= Q(1, 2) for x in p[1:])
    assert max(p[48:]) <= Q(1, 8)
    checked = 0
    for n in range(25, 96):
        a, h = p[n], (p[n//2] if n % 2 == 0 else Q(0))
        pairs = [(p[i], p[n-i]) for i in range(1, (n+1)//2)]
        v = sum(x*y for x, y in pairs)
        assert v == 1-a-h*h/2
        for w in ({Q(0), Q(1), 1-h/(2*(1-a))} if h else {Q(0), Q(1)}):
            assert 0 <= w <= 1
            if not w:
                assert all(x+y <= 1 for x,y in pairs)
                continue
            lower, upper = [], []
            for x, y in pairs:
                q = w*x*y/v
                assert 0 < 2*q < 1 and 1+q-x-y > 0
                lower.append((2-x-y)*q/((1-2*q)*(1+q-x-y)))
                upper.extend((z-q)*(1-2*q)/((1-z)*q) for z in (x,y))
            beta = (max(lower)+min(upper))/2
            assert 0 < beta and max(lower) <= min(upper)
            for x, y in pairs:
                q = w*x*y/v
                u = [(z-q)/(1-q) for z in (x,y)]
                assert all(t-(1-t)*q*beta/(1-2*q) >= 0 for t in u)
                assert sum(t+(1-t)*q/(beta*(1-2*q)) for t in u) <= 1
                checked += 1
    print('tilted matching:', checked, 'edge/positive-branch checks on targets 25..95')
    assert Q(8,111) < Q(1,13) and Q(111,64) > Q(5,3)
    assert Q(2,3)*Q(11,13) > Q(1,2)
    assert Q(5,8) + Q(1,6)*Q(15,11) < 1


def windows():
    for width, end in [(1,20),(2,18)]:
        data = read(f'window_{width}_priced_3_4_{end}.json')['laws']
        assert set(map(int, data)) == set(range(1,end+1))
        shared = {}
        for n in range(1,end+1):
            values = moments(prefix(data,n),n,range(max(1,n-width+1),n+1),4)
            for c,v in values.items():
                assert shared.setdefault(c,v) == v
        print('M=4 width', width, 'end', end, 'atoms', sum(map(len,data.values())))
    rows = read('window_3_priced_3_4_16.json')['dual']
    coef = defaultdict(int)
    checked = 0
    for n in range(1,17):
        value = [0]*(1<<n)
        for inds,c in rows[str(n)]:
            assert type(c) is int and len(inds)<=2 and all(1<=i<=n for i in inds)
            m = sum(1<<(i-1) for i in inds)
            coef[m] += c
            value[m] += c
        # Boolean zeta transform computes the polynomial on every assignment.
        for i in range(n):
            step=1<<i
            for left in range(step,1<<n,2*step):
                for mask in range(left,left+step):
                    value[mask] += value[mask-step]
        for mask,x in enumerate(value):
            nums = {0}|{i+1 for i in range(n) if mask>>i&1}
            if all(int(t>=4)<=sum(t-i in nums for i in nums)<=3
                   for t in range(max(1,n-2),n+1)):
                checked+=1
                assert x>=0
    assert coef.pop(0)==-6462295 and set(coef.values())=={0}
    print('width 3 separator:', checked, 'admissible columns, constant -6462295')
    sets = [{0}]
    for n in range(1,17):
        sets = [a for s in sets for a in [s,s|{n}]
                if int(n>=4)<=sum(n-i in a for i in a)<=3]
        if n==15:
            assert sets
            example = sorted(sets[0])
    assert not sets
    print('integral control through 15:', example, 'no extension to 16')


def circle_and_cut():
    data=read('cyclic17.json')
    assert set(map(int,data))==set(range(17))
    for n in range(17):
        obs=moments(data[str(n)],16,[(n-i)%17 for i in range(3)],0,17)
        assert all(x==(Q(3,10) if i==j else Q(17,200)) for (i,j),x in obs.items())
    print('Z/17 width 3:', sum(map(len,data.values())), 'atoms, all residues covered')
    data=read('joint_cut.json')
    poly={int(k):v for k,v in data['coeff'].items()}
    def evaluate(mask):
        return sum(v for k,v in poly.items() if mask&k==k)
    legal=[]
    for m in range(16):
        A={0}|{i+1 for i in range(4) if m>>i&1}
        if all(sum(n-i in A for i in A)<=3 for n in (3,4)):
            legal.append(evaluate(m))
    p=profile(4)
    E=Q(0)
    for k,v in poly.items():
        term=Q(v)
        for i in range(4):
            if k>>i&1:term*=p[i+1]
        E+=term
    assert min(legal)==0 and E==Q(-1431,40000)
    print('two-target cut (3,4):', len(legal), 'legal masks, expectation', E)


def quartic():
    checks = 0
    for s in range(1,11):
        for mask in range(1<<s):
            points = {0}|{j for j in range(1,s+1) if mask>>(j-1)&1}
            t = sum((s-i in points) for i in points if 2*i<s)
            h = int(s%2==0 and s//2 in points)
            r = sum((i+j==s) for i in points for j in points)
            u = t+h
            for score, allowed in [(t*(t-1), r<=3), ((t-1)*(t-1+h), 1<=r<=3),
                                   ((u-1)*(u-2), 1<=r<=4)]:
                assert score>=0 and (score==0)==allowed
                checks += 1
    print('quartic zero sets:',checks,'comparisons to ordered counts')

if __name__=='__main__':
    assert __debug__
    finite()
    matching()
    windows()
    circle_and_cut()
    quartic()
    from verify_anchor import check
    check()
