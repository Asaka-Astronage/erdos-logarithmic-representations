"""Construct exact common two-point laws for the eight allowed ratio orbits."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / '05'))
from finite_rows import lift


def construct():
    modulus = 19
    units = range(1, modulus)
    ratios = (2, 3, 6, 7, 8, 9, 14, 18)
    # Inverse ratios represent the same unordered pair orbit.
    pair_mass = {2: 0, 3: 17, 4: 21, 6: 15, 7: 18, 8: 11, 9: 23, 14: 11, 18: 0}
    atoms = [1]
    for j in units:
        incompatible = {(-j) % modulus, (2*j) % modulus, (10*j) % modulus}
        ban = sum(1 << i for i in incompatible if 0 < i < j)
        atoms += [a | (1 << j) for a in atoms if not a & ban]
    atoms = np.asarray(atoms)
    masks = [0] + [1 << i for i in units]
    target = [Fraction(1)] + [Fraction(62, 240)] * len(units)
    for i, j in combinations(units, 2):
        ratio = j * pow(i, -1, modulus) % modulus
        numerator = pair_mass[min(ratio, pow(ratio, -1, modulus))]
        if numerator:
            masks.append((1 << i) | (1 << j))
            target.append(Fraction(numerator, 240))
    features = np.array(masks)[:, None]
    matrix = ((features & atoms) == features).astype(np.int8)
    counts = {s: sum((atoms >> i) & (atoms >> ((s-i) % modulus)) & 1 for i in range(modulus))
              for s in (1, *ratios)}
    laws = {}
    for t in ratios:
        ok = (counts[1] > 0) & (counts[1] <= 2) & (counts[t] > 0) & (counts[t] <= 2)
        local = matrix[:, ok]
        fit = linprog(np.zeros(local.shape[1]), A_eq=csr_matrix(local),
                      b_eq=[float(v) for v in target], method='highs-ds')
        if not fit.success:
            raise ArithmeticError(f'could not locate a support for ratio {t}')
        support = np.flatnonzero(fit.x > 1e-10)
        weights = lift(local[:, support], target)
        laws[t] = [[int(a), int(w)] for a, w in zip(atoms[ok][support], weights) if w]
        print(f'ratio {t}, {len(laws[t])} exact positive atoms')
    return laws


if __name__ == '__main__':
    Path('joint19.json').write_text(json.dumps(construct(), separators=(',', ':')) + '\n')
