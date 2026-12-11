"""Compare the root model's ordered fibers with the witness and a small direct census."""
from argparse import ArgumentParser
from collections import Counter
import monodromy as m


def evaluate(f, r):
    value = 0
    for c in reversed(f):
        value = (value*r+c) % m.P
    return value


def regular_fiber(triple, y, z):
    """Return None when the chosen étale presentation degenerates."""
    cross = triple[0] < 3 <= triple[2]
    repeat = max(Counter(triple).values())
    degree = (9 if repeat==1 else 4) if cross else 3
    if repeat == 1 and not cross:
        x = m.X*pow(27, -1, m.P) % m.P
        y_pair = z if triple[0] >= 3 else y
        h = (810*x*x-y_pair)*pow(324, -1, m.P) % m.P
        if h*(29160*x*x+4320*x+7-5832*h)*(2916*x+216) % m.P == 0:
            return None
    f = m.form(triple, y, z)
    if len(f) != degree+1 or len(m.gcd(f,m.derivative(f))) != 1:
        return None
    pair = m.pair_test(triple,y,z)
    if pair is not None and len(m.gcd(f,pair)) != 1:
        return None
    pattern = m.factor_degrees(f)
    count, size = pattern.count(1), degree
    if pair is not None:
        i = next(i for i in triple if triple.count(i)==2)
        a = m.COLORS[i%3][0]
        roots = [r for r in range(m.P) if evaluate(f,r)==0]
        assert len(roots) == count
        count = 2*sum(pow(a*evaluate(pair,r)%m.P,(m.P-1)//2,m.P)==1 for r in roots)
        size *= 2
    if repeat == 3:
        count = 6 if pattern==(1,1,1) else 0
        size = 6
    return pattern, size, count


def check_witness():
    m.P, m.X, y = 9011, 2411, 4319
    assert pow(170, (m.P-1)//2, m.P) == m.P-1
    print("colors root_degrees ordered_degree rational_ordered_inputs")
    for triple in m.TYPES:
        fiber = regular_fiber(triple, y, y)
        assert fiber is not None
        pattern, size, count = fiber
        assert count == 0
        print("".join(map(str,triple)), ",".join(map(str,pattern)), size, count)


def cross_check():
    m.P, m.X = 101, 11
    points = []
    for i in range(6):
        a,c,d,e = m.COLORS[i%3]
        color = []
        for t in range(m.P):
            y, z = a*t*t % m.P, ((c*t+d)*t+e)*t % m.P
            color.append((y,z) if i<3 else (z,y))
        points.append(color)
    good, inputs = 0, 0
    for t in m.TYPES:
        i,j,k = t
        counts = Counter()
        for r, (y1,z1) in enumerate(points[i]):
            for s, (y2,z2) in enumerate(points[j]):
                y3,z3 = points[k][(m.X-r-s)%m.P]
                counts[(y1+y2+y3)%m.P,(z1+z2+z3)%m.P] += 1
        assert counts.total() == m.P*m.P
        for y in range(m.P):
            for z in {y,(7*y+13)%m.P}:
                fiber = regular_fiber(t,y,z)
                if fiber is not None:
                    assert fiber[2] == counts[y,z], (t,y,z)
                    good += 1
                    inputs += fiber[2]
    print("prime types directly_enumerated_inputs regular_type_targets_checked regular_inputs")
    print(m.P, len(m.TYPES), len(m.TYPES)*m.P**2, good, inputs)


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--cross-check', action='store_true')
    if parser.parse_args().cross_check:
        cross_check()
    else:
        check_witness()
