"""Independently enumerate triples of the delivered witnesses (Python stdlib)."""
import argparse
import csv
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path


def verify(p):
    base = Path(__file__).resolve().parent
    witness = next(row[1:] for line in (base/"witnesses.txt").read_text().splitlines()
                   if (row := list(map(int,line.split())))[0] == p)
    n = p**3
    assert len(set(witness)) == len(witness) and all(0 <= x < n for x in witness)
    points = [(x%p,x//p%p,x//(p*p)) for x in witness]
    counts = [[0]*n for _ in range(2)]
    pairs = [[0]*n for _ in range(2)]
    def key(x,y,z):
        return x%p + p*(y%p) + p*p*(z%p)
    for i,j in combinations_with_replacement(range(len(points)),2):
        (a,b,c),(x,y,z) = points[i],points[j]
        weight = 1 if i == j else 2
        pairs[0][(witness[i]+witness[j])%n] += weight
        pairs[1][key(a+x,b+y,c+z)] += weight
        for k in range(j,len(points)):
            u,v,w = points[k]
            weight = 1 if i == k else 3 if i == j or j == k else 6
            counts[0][(witness[i]+witness[j]+witness[k])%n] += weight
            counts[1][key(a+x+u,b+y+v,c+z+w)] += weight
    with (base/f"dual_{p}.csv").open() as csv_file:
        expected = next(csv.DictReader(csv_file))
    for h, data in [(2,pairs),(3,counts)]:
        for group,hist in zip(("cyclic","field"),data):
            assert max(hist) == int(expected[f"{group}_R{h}"])
            assert sum(hist) == len(points)**h
            if h == 3:
                assert min(hist) > 0
    plane = 0
    normals = [(a,b,1) for a,b in product(range(p),repeat=2)]
    normals.extend((a,1,0) for a in range(p))
    normals.append((1,0,0))
    for a,b,c in normals:
        bins = [0]*p
        for x,y,z in points:
            bins[(a*x+b*y+c*z)%p] += 1
        plane = max(plane,max(bins))
    assert plane == int(expected["max_plane"])
    line_pairs = Counter()
    for first,second in combinations(points,2):
        delta = tuple((b-a)%p for a,b in zip(first,second))
        pivot = next(i for i,v in enumerate(delta) if v)
        inv = pow(delta[pivot],-1,p)
        direction = tuple(v*inv % p for v in delta)
        intercept = tuple((a-first[pivot]*v)%p for a,v in zip(first,direction))
        line_pairs[direction,intercept] += 1
    line = int(expected["max_line"])
    assert max(line_pairs.values()) == line*(line-1)//2
    print(f"p={p} size={len(points)} full coverage, pair, triple, plane and line maxima verified")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p",type=int,choices=[11,17,23,31,41])
    verify(parser.parse_args().p)
