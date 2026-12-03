"""Finite tests of a designated ordinary sum in the reflected-layer construction."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from random import Random


def convolution(a, b, length):
    def pack(items):
        v = bytearray(2 * (length + 1))
        for x in items:
            v[2 * x] = 1
        return int.from_bytes(v, 'little')
    prod = (pack(a) * pack(b)).to_bytes(4 * length + 2, 'little')
    return [int.from_bytes(prod[i:i+2], 'little') for i in range(0, len(prod), 2)]


def make_rows(length, pivots, rng):
    k, l = pivots
    h = k + l
    labels = [rng.choice((0, 0, 0, 0, 1, 2)) for _ in range(length+1)]
    for j in (k, l):
        labels[j-1:j+2] = [0, 0, 0]
    labels[k], labels[l] = 1, 2
    keep = [set(), set(), set()]
    for i, color in enumerate(labels):
        if not color or (i > 0 and labels[i-1]) or (i < length and labels[i+1]):
            continue
        if i not in pivots and 0 <= h-i <= length and labels[h-i] == 3-color:
            continue
        keep[color].add(i)
    return keep[1:]


def masks_test():
    length = 16384
    rng = Random(20261130)
    for pivots in ((6810, 10200), (4610, 11402)):
        first, second = make_rows(length, pivots, rng)
        occupied = first|second
        assert not any(x+1 in occupied for x in occupied)
        counts = [convolution(a, b, length) for a, b in
                  ((first, first), (first, second), (second, second))]
        h0 = sum(pivots)
        assert counts[1][h0] == 1 and pivots[0] in first and pivots[1] in second
        targets = range(length//2, 3*length//2+1)
        minima = [min(c[h] for h in targets if h != h0) for c in counts]
        assert min(minima)>0 and counts[0][h0] and counts[2][h0]
        print('row length, anchor rows, counts, guarded sum multiplicity, other minima',
              length+1, pivots, (len(first), len(second)), counts[1][h0], minima)


def low_test():
    for m, B in ((9, [0, 1, 3, 4]), (25, [0, 1, 3, 5, 6, 8, 14, 18])):
        reps = [[] for _ in range(m)]
        for a, b in combinations_with_replacement(B, 2):
            reps[(a+b)%m].append((a,b))
        edges = [s[0] for s in reps if len(s)==1 and 0<s[0][0]<s[0][1]]
        # Pick two distinct colors and a dense bipartite part of the unique-edge graph.
        masks = range(1<<len(B))
        choices = [frozenset(a for i,a in enumerate(B) if t>>i&1) for t in masks]
        color = max(choices, key=lambda S: sum((a in S)!=(b in S) for a,b in edges))
        E = [(a,b) if a in color else (b,a) for a,b in edges if (a in color)!=(b in color)]
        assert E
        T = 16**5
        N = 2*T
        shift = N % m
        lp, ld = 45*T//(100*m), 60*T//(100*m)
        lm = (N-shift)//m-1-lp
        le = (420*T)//(100*m)-lm
        for a,b in E:
            xp, yp = m*lp+a, m*ld+b
            xm, ym = shift+m*lm+(-a)%m, shift+m*le+(-b)%m
            assert xp+xm==N and 104*T<=100*(xp+yp)<106*T and 416*T<=100*(xm+ym)<424*T
        # Remove arbitrary sets of anchor points on both signed layers.
        # Each surviving common edge supplies a left endpoint at the prescribed sum.
        degrees = {a: sum(x==a for x,y in E) for a,b in E}
        maxdegree = max(degrees.values())
        failed = [sum(a not in S or b not in S for a,b in E) for S in choices]
        for i,S in enumerate(choices):
            for j,U in enumerate(choices):
                matches = len(S&U&degrees.keys())
                assert failed[i]+failed[j]+maxdegree*matches>=len(E)
        print('modulus, unique two-color edges, largest degree, mask pairs, prescribed ordinary sum',
              m,len(E),maxdegree,len(choices)**2,N)


if __name__=='__main__':
    main,aux = (F(28,100),F(76,100)),(F(80,100),F(83,100))
    assert max(main[1],aux[1])+aux[1]/4 < F(104,100)
    assert main[0]+aux[0] > F(106,100) and 4*main[0] > F(106,100)
    for x in (F(35,100),F(60,100)):
        assert min(main[1],x-aux[0]/16)-max(main[0],x-aux[1]/16)>=F(3,1600)
    masks_test()
    low_test()
