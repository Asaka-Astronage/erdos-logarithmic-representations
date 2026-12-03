"""Integer controls for two windows. No numerical convolution or wrap approximation."""
from collections import Counter
from itertools import combinations, product
from math import gcd
from random import Random


def counts(values):
    return Counter(a+b for a,b in combinations(values,2))


def digit_control(p):
    q = 4*p*p+1
    v = [2*p*i + i*i % p for i in range(p)]
    d = max(v)
    t = sorted(set(range(5*p)) | set(range(q-d-5*p, q-d)))
    assert min(t) == 0 and max(t)+d == q-1
    mixed = Counter(a+b for a in v for b in t)
    assert set(mixed) == set(range(q))
    m = q**3
    print('original digits',p,'L',m,'high',p**3,'low',len(t)**3,
          'mixed_min_max',(min(mixed.values())**3,max(mixed.values())**3),
          'integer_high_four', (p*(p-1)//2)**3)
    if p == 3:
        z = sorted(a+q*b+q*q*c for a,b,c in product(t,repeat=3))
        y = sorted(m+a+q*b+q*q*c for a,b,c in product(v,repeat=3))
        cross = Counter(a+b for a in z for b in y)
        assert set(cross) == set(range(m,2*m))
        assert max(z)*2 < 2*m
        hh = counts(y)
        assert max(hh.values()) == 4 and sum(c==4 for c in hh.values()) == (p*(p-1)//2)**3
        print('original direct cross pairs',len(z)*len(y),'hot unchanged',sum(c==4 for c in hh.values()))


def modular_digit(p):
    nonresidue = next(m for m in range(1,p) if pow(m,(p-1)//2,p) != 1 and
                      all(n % p for n in (m+1,3*m+1,m+3)))
    base = 8*p*p
    digit = {(u+p*e+8*p*(k*u*u % p)) % base
             for k, shifts in ((nonresidue+1,(-3,-2,-1)),
                               (nonresidue*(nonresidue+1),(3,6,9)),
                               (2*nonresidue,(0,1,3,4)))
             for u in range(p) for e in shifts}
    curve = [u+8*p*(2*nonresidue*u*u % p) for u in range(p)]
    v = max(([x for x in curve if x < base//2],
             [x for x in curve if x >= base//2]),key=len)
    r = Counter((x+y) % base for x in digit for y in digit)
    assert len(r) == base and max(r.values()) <= 32
    assert set(v) <= digit and len({(x+y) % base for x,y in combinations(v,2)}) == len(v)*(len(v)-1)//2
    assert len({(x+y) % base for x in v for y in v}) == len(v)*(len(v)+1)//2
    print('DSZ',p,'base',base,'B',len(digit),'V',len(v),'min_max',min(r.values()),max(r.values()))


def lift_control():
    base = 7
    digit, v = (0,1,3,4), (0,1,3)
    m = base**3
    def words(values):
        return [a+base*b+base*base*c for a,b,c in product(values,repeat=3)]
    rng = Random(20261203)
    unit = 17
    assert gcd(unit,m) == 1
    low_residues = [(unit*a)%m for a in words(digit)]
    high_residues = [(unit*a)%m for a in words(v)]
    assert len(set(low_residues)) == len(low_residues)
    z = [a+j*m for a in low_residues for j in range(9)]
    candidates = ([13*m+a+rng.randrange(2)*m for a in high_residues] for _ in range(128))
    y = max(candidates, key=lambda pts: sum(k == 4 for k in counts(pts).values()))
    all_counts = counts(y+z)
    high_counts = counts(y)
    hot = [f for f,k in high_counts.items() if k==4]
    assert hot and all(16*m <= f < 32*m and all_counts[f]==4 for f in hot)
    assert all(all_counts[s] for s in range(8*m,16*m))
    print('control direct', 'L',8*m,'Z',len(z),'Y',len(y),'first_holes',0,
          'hot',len(hot),'global_max_U',max(all_counts.values()),
          'other_second_ge5',sum(all_counts[f]>=5 for f in range(16*m,32*m)))


if __name__ == '__main__':
    for prime in (3,5,11,19,31):
        digit_control(prime)
    for prime in (7,11,17,31):
        modular_digit(prime)
    lift_control()
