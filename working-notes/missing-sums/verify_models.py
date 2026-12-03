"""Direct carry checks for Kuang--Wang and explicit three-parabola packet instances."""
import itertools
import json
import os
import random
from functools import lru_cache

from finite_search import profile


@lru_cache(maxsize=None)
def transitions(digit, allow_a, allow_b, large_a, large_b, states):
    next_states = set()
    for carry, met_a, met_b in states:
        for a in range(4 if allow_a else 1):
            b = (digit - carry - a) % 4
            if b and not allow_b:
                continue
            next_states.add(((a + b + carry) // 4, met_a or bool(a and large_a),
                             met_b or bool(b and large_b)))
    return tuple(sorted(next_states))


def labels_for(m, threshold):
    return [(i, b) for i in range(1, m.bit_length() + 1)
            if threshold(i) < m for b in (0, 1)]


def has_sum(digits, threshold):
    for (i, a), (k, b) in itertools.combinations_with_replacement(labels_for(len(digits), threshold), 2):
        states = ((0, False, False),)
        for j, digit in enumerate(digits):
            states = transitions(digit, j >> (i - 1) & 1 == a, j >> (k - 1) & 1 == b,
                                 j >= threshold(i), j >= threshold(k), states)
            if not states:
                break
        if (0, True, True) in states:
            return True
    return False


def forced_word(m, s, threshold, rng):
    digits = [0] * m
    for j in range(m):
        if all(j < threshold(i) or (j + 1) % (1 << i) == 0 for i in range(1, s + 1)):
            digits[j] = rng.randrange(4)
    for j in [0, m - 1] + [(1 << k) - 1 for k in range(1, s + 1)]:
        digits[j] = 3
    return digits


def kw():
    small = lambda i: 2 ** i
    m = 7
    labels = labels_for(m, small)
    aset = set()
    for i, b in labels:
        allowed = [j for j in range(m) if j >> (i - 1) & 1 == b]
        for word in itertools.product(range(4), repeat=len(allowed)):
            a = sum(v * 4 ** j for j, v in zip(allowed, word))
            if a >= 4 ** small(i):
                aset.add(a)
    sums = {a + b for a in aset for b in aset if a + b < 4 ** m}
    for n in range(4 ** m):
        digits = [(n >> (2 * j)) & 3 for j in range(m)]
        assert (n in sums) == has_sum(digits, small)
    print(json.dumps(dict(test="all toy carry automaton vs direct pairs", digits=m,
                          targets=4 ** m, points=len(aset), missing_including_zero=4 ** m - len(sums))))
    actual = lambda i: 16 * 4 ** i
    rng = random.Random(19723)
    for s in (1, 2, 3, 4):
        m = actual(s + 1)
        for _ in range(6):
            assert not has_sum(forced_word(m, s, actual, rng), actual)
        # A positive control with one high digit for each side of the first partition.
        represented = [0] * m
        represented[-1] = represented[-2] = 2
        assert has_sum(represented, actual)
        print(json.dumps(dict(test="published thresholds", s=s, digits=m,
                              verified_missing=6, verified_covered=1)))


def packet(p, last):
    modulus = p * p
    low = sorted({(x + p * ((k * x * x) % p) + c * p) % modulus
                  for x in range(p) for k in (3, 4, 6) for c in (0, -1)})
    cyclic = [0] * modulus
    for a in low:
        for b in low:
            cyclic[(a + b) % modulus] += 1
    assert min(cyclic) >= 1 and max(cyclic) <= 128
    points = set()
    for e in range(last + 1):
        d = 2 ** e
        q = d * d
        upper = {d * i for i in range(d)} | {(d + 1) * i for i in range(d)}
        new_modulus = modulus * q
        block = {c + modulus * ((h + j) % q)
                 for j, c in enumerate(low) for h in upper}
        for t in range(1, 7):
            points.update(b + t * new_modulus for b in block)
    x = 12 * modulus * 4 ** last
    result = profile(points, x)
    # Bitset union independently verifies every integer in the whole promised interval.
    mask = sum(1 << a for a in points)
    sums = 0
    for a in points:
        sums |= mask << a
    first = 3 * modulus
    length = x - first + 1
    assert (sums >> first) & ((1 << length) - 1) == (1 << length) - 1
    assert result["holes"] <= first - 1
    del result["points"]
    print(json.dumps(dict(test="finite packet", prime=p, largest_d=2 ** last,
                          low_peak=max(cyclic), covered_from=first, **result)))


if __name__ == "__main__":
    if os.getloadavg()[0] > 18:
        raise SystemExit("One-minute load exceeds 18.")
    kw()
    for p, e in ((13, 1), (13, 2), (13, 3), (29, 2)):
        packet(p, e)
