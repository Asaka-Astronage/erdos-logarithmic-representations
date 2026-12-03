"""Small checks for the pair-packing criterion, including full integer cuts."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys

from check import pair_counts


def row_probability(cap, occupants):
    if occupants > cap:
        return Fraction(0)
    values = product(range(cap), repeat=occupants)
    return Fraction(sum(len(set(xs)) == occupants for xs in values), cap**occupants)


def colour_check():
    probabilities = 0
    for cap in (2,3,4):
        for occupants in range(cap+1):
            assert row_probability(cap,occupants) >= Fraction(1,2**(occupants*(occupants-1)//2))
            probabilities += 1
    # Two packed witnesses with one shared vertex, and two nontrivial test rows.
    vertices = tuple(range(7))
    packed = [(0,1,2,3), (0,4,5,6)]
    rows = [((0,1,4),2), ((1,2,3,4,5),3)]
    witnesses = [set(q) for q in packed]
    expected = sum(row_probability(2,len(q.intersection(rows[0][0]))) *
                   row_probability(3,len(q.intersection(rows[1][0]))) for q in witnesses)
    quartets = [set(q) for q in combinations(vertices,4)]
    feasible = [q for q in quartets if all(len(q.intersection(r))<=c for r,c in rows)]
    survivors = samples = 0
    for lists in product(*(list(product(range(c),repeat=len(r))) for r,c in rows)):
        edges = set()
        for (row, _), colours in zip(rows,lists):
            edges.update((u,v) for (u,a),(v,b) in combinations(zip(row,colours),2) if a==b)
        def survives(q):
            return all(u not in q or v not in q for u,v in edges)
        survivors += sum(survives(q) for q in witnesses)
        assert all(q in feasible for q in quartets if survives(q))
        samples += 1
    assert Fraction(survivors,samples) == expected
    print("row probabilities",probabilities,"colourings",samples,"surviving-packed sum",survivors,
          "mean",expected,"feasible quartets",len(feasible))


def affine(q):
    vertices = list(product(range(4),range(q)))
    feasible = []
    for a,b,c,d in product(range(q),repeat=4):
        if (a+b-c)%q == (a+2*b-d)%q == 0:
            feasible.append(tuple((i,t) for i,t in enumerate((a,b,c,d))))
    incidences = Counter(pair for quad in feasible for pair in combinations(quad,2))
    assert max(incidences.values()) == 1 and len(feasible) == q*q
    triples = [(a,b,z) for a,b,z in product(range(q),repeat=3) if (a+b-z)%q]
    other = [(a,b,z) for a,b,z in product(range(q),repeat=3) if (a+2*b-z)%q]
    assert len(triples)+len(other) == 2*q*q*(q-1)
    print("affine",q,len(vertices),len(feasible),q*q,3*(len(triples)+len(other)))


def previous_generator():
    # Reuse the prior deterministic finite set generator, imported without bytecode.
    here = Path(__file__).resolve().parent
    path = here.parent / "independent-selection" / "roots.py"
    # Its 'from check import sums' refers to the module in its own directory.
    prior_check_spec = spec_from_file_location("prior_check", path.with_name("check.py"))
    prior_check = module_from_spec(prior_check_spec)
    prior_check_spec.loader.exec_module(prior_check)
    saved = sys.modules.get("check")
    sys.modules["check"] = prior_check
    try:
        spec = spec_from_file_location("prior_roots",path)
        module = module_from_spec(spec)
        spec.loader.exec_module(module)
        return module.cap_set
    finally:
        sys.modules["check"] = saved


def integer_checks():
    cap_set = previous_generator()
    for n in (32,64,128):
        sample = all_good = packed_total = hit_total = right_three = 0
        for seed in range(12):
            points,counts = cap_set(n,seed)
            for s in range(n,2*n):
                if counts[s] != 4:
                    continue
                cut = s//2+1
                high = {z for z in points if cut <= z < 4*cut}
                high_counts = pair_counts(high)
                b = sorted(y for y in high if y<=s)
                # Rows of size at most their capacity impose no condition.
                by_row = {}
                for y in b:
                    for z in high:
                        f = s-y+z
                        if 2*cut<=f<4*cut:
                            by_row.setdefault(f,set()).add(y)
                constraints = [(r,4-high_counts[f]) for f,r in by_row.items()
                               if high_counts[f] <= 3 and len(r)>4-high_counts[f]]
                energy = sum(len(r)*(len(r)-1)//2 for r,cap in constraints if cap>=2)
                assert 2*energy <= 9*len(points)**2
                used = set()
                packing = []
                quartets = []
                for q in combinations(b,4):
                    if not all(len(set(q)&r)<=cap for r,cap in constraints):
                        continue
                    quartets.append(q)
                    edges = set(combinations(q,2))
                    if not edges & used:
                        used |= edges
                        packing.append(q)
                assert all(any(e in used for e in combinations(q,2)) for q in quartets)
                assert sum((len(set(q)&r)*(len(set(q)&r)-1)//2)
                           for q in packing for r,cap in constraints if cap>=2) <= energy
                sample += 1
                right_three += any(cap==1 for r,cap in constraints)
                all_good += len(quartets)
                packed_total += len(packing)
                hit_total += len(used)
        print("integer",n,"targets",sample,"active-three",right_three,"quartets",all_good,
              "greedy-packed",packed_total,"hitting-pairs",hit_total)


if __name__ == "__main__":
    colour_check()
    for prime in (3,5,7,11):
        affine(prime)
    integer_checks()
