"""Band arithmetic and exhaustive tests of the trace-one triple construction."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from pathlib import Path
import sys

# Read the previous round's finite field and actual two-move record generator.
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'costas-transfer'))
from integer_model import CENTERS, Stage, BinaryField

TARGET = 110000
BLOCK = 89002
FULL = 2 * BLOCK


def centers(shared_one):
    old = list(CENTERS)
    if shared_one:
        old[11] = 12752
    values = [11*b for b in old] + [BLOCK]
    candidates = [i for i, w in enumerate(values) if TARGET/2 < w < TARGET]
    return values + [FULL-TARGET+values[i] for i in candidates], candidates


def check_centers(shared_one):
    values, indices = centers(shared_one)
    rows = defaultdict(list)
    for i, j in combinations_with_replacement(range(len(values)), 2):
        rows[values[i]+values[j]].append((i, j))
    assert len(set(values)) == 34 and len(indices) == 13
    assert all(TARGET < z < 2*TARGET for z in values[21:])
    assert rows[FULL] == [(4, 21), (5, 22), (6, 23), (7, 24), (20, 20)]
    assert all(len(pairs) <= 4 for n, pairs in rows.items() if n != FULL)
    assert all(len(pairs) == 1 or all(i != j for i, j in pairs)
               for n, pairs in rows.items() if n != FULL)
    for n in (TARGET, 11*14540, 11*15716):
        assert len(rows[n]) == 4 and all(j < 20 for i, j in rows[n])
    hh = Counter(values[i]+values[j] for i, j in combinations_with_replacement(
        (i for i in range(20) if values[i] > TARGET/2), 2))
    moves = Counter(values[j]-values[i] for i in range(4)
                    for j in range(20) if values[j] >= values[i])
    assert [(d, moves[d], hh[TARGET+d]) for d in sorted(moves) if moves[d]>1] == [
        (0, 4, 0), (11*4540, 2, 2), (11*5716, 2, 2)]
    # The optional prefix detector is a new point band at the old four-row center.
    extra_sums = [FULL+v for v in values+[FULL]]
    assert len(set(extra_sums)) == len(extra_sums) and set(extra_sums).isdisjoint(rows)
    gap = min(abs(v-s) for v in values for s in rows)
    print(f'shared={1 if shared_one else 2} centers={len(values)} '
          f'unordered_band_pairs={sum(map(len,rows.values()))} '
          f'row_multiplicities={dict(sorted(Counter(map(len,rows.values())).items()))} '
          f'min_point_sum_center_distance={gap} optional_new_unique_sums={len(extra_sums)} special={rows[FULL]}')


def triples(k):
    field, q = BinaryField(2*k), 2**k
    m = field.m
    line = [a for a in range(m) if field.powers[a] ^ field.powers[a*q % m] == 1]
    hits = defaultdict(list)
    for a, b in combinations_with_replacement(line, 2):
        if a < b:
            for c in line:
                if c not in (a, b):
                    hits[(a+b-c) % m].append((a, b, c))
    expected = set(range(m)) - set(line) - {0}
    assert set(hits) == expected
    minimum = q
    for items in hits.values():
        loads = Counter(z for triple in items for z in triple)
        assert max(loads.values()) <= 2 and 2*len(items) >= q-2
        used = set()
        count = 0
        for triple in items:
            if used.isdisjoint(triple):
                used.update(triple)
                count += 1
        minimum = min(minimum, count)
        assert 8*count >= q-2
    print(f'q={q} line={len(line)} exceptional_scalar_log=0 '
          f'off_line_nonspecial={len(hits)} '
          f'triples_per_residue={sorted(set(map(len,hits.values())))} '
          f'min_greedy_disjoint={minimum}')


if __name__ == '__main__':
    for mode in (False, True):
        check_centers(mode)
    for k in (2, 3, 4, 5, 6):
        triples(k)
