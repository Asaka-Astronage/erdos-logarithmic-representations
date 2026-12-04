"""Finite tests for REPORT. No external modules. All pairs are ordered."""
from collections import Counter
from itertools import product
from math import isqrt

from carry_census import extremizers, longest


def digits(x, d):
    word = []
    while x:
        x, digit = divmod(x, d)
        word.append(digit)
    return word


def support(x, d):
    return {i for i, digit in enumerate(digits(x, d)) if digit}


def runs(a, b, d):
    carry = length = best = 0
    while a or b or carry:
        a, x = divmod(a, d)
        b, y = divmod(b, d)
        carry = (x + y + carry) // d
        length = length + 1 if carry else 0
        best = max(best, length)
    return best


def check_fixed_length_counterexample():
    m = 11
    target = ((1 << m)-1) << m

    def in_A(x):
        return x == 0 or x % 2 == 1 or x.bit_count() <= 1+isqrt(x.bit_length())

    even_pairs = sum(in_A(x) and in_A(target-x) for x in range(0, target//2+1, 2))
    # For odd pairs verify the carries out of the low m positions all equal 1.
    mask = (1 << m)-1
    for x in range(1, target//2+1, 2):
        carries = (target ^ x ^ (target-x)) >> 1
        assert carries & mask == mask
    assert even_pairs == 0 and runs(1, target-1, 2) == m
    print(f"global fixed-length counterexample m={m}: no even-even pairs, minimum length={m}")


def check_windows():
    for d in range(2, 8):
        for a, b in product(range(96), repeat=2):
            length = runs(a, b, d)
            union = support(a, d) | support(b, d)
            ends = support(a+b, d)
            windows = [set(range(max(0, end-length), end+1)) for end in ends]
            assert union <= set().union(*windows)
            assert all(window & union for window in windows)
            assert length <= len(union)
            if d == 2:
                assert length == longest(a, b)
    print("window lemma: 55296 ordered cases, six radices")


def check_census():
    for N in range(10):
        for K in range(1, 6):
            found = set()
            for mask in range(1 << N):
                A = (0,) + tuple(i+1 for i in range(N) if (mask >> i) & 1)
                r = Counter(x+y for x, y in product(A, repeat=2))
                if all(1 <= r[n] <= K for n in range(N+1)):
                    found.add(A)
            assert found == set(extremizers(N, K))
    landmarks = [
        (2, 5, (0, 1, 3, 5)),
        (4, 55, (0, 1, 2, 4, 5, 7, 11, 16, 19, 24, 32, 40, 45, 53)),
        (5, 69, (0, 1, 3, 4, 5, 6, 10, 15, 17, 23, 31, 39, 47, 55, 63)),
    ]
    for K, N, A in landmarks:
        assert A in set(extremizers(N, K))
    print("prefix enumeration agrees with direct masks in 50 cases and all three named witnesses")


def check_boxes():
    # Exact homomorphism density inequality, with repetitions.
    for k, m in [(2, 3), (3, 2)]:
        grid = list(product(range(m), repeat=k))
        corners = list(product(range(2), repeat=k))
        requirements = []
        for choices in product(range(m), repeat=2*k):
            edges = {tuple(choices[2*i + corner[i]] for i in range(k)) for corner in corners}
            requirements.append(sum(1 << grid.index(edge) for edge in edges))
        for mask in range(1 << len(grid)):
            boxes = sum((mask & needed) == needed for needed in requirements)
            assert boxes * len(grid)**(2**k) >= len(requirements)*mask.bit_count()**(2**k)
    print("box inequality: all 512 subsets of a 3x3 grid and 256 subsets of a 2x2x2 grid")


def check_long_cube():
    # Each selected anchor contributes a long carry; words are indexed by site.
    k, s = 4, 9
    parts = [[(2*i+j+1)*(s+1) for j in range(2)] for i in range(k)]
    def local(t):
        u = (1 << (s-1)) + 2*(t//(s+1)) + 1
        return u << (t-s)
    A, left, targets = set(), set(), []
    for choice in product(*parts):
        n = sum(1 << t for t in choice)
        x = sum(local(t) for t in choice)
        A.update((x, n-x))
        left.add(x)
        targets.append(n)
    middle = sum(local(t) for part in parts for t in part)
    assert len(left) == 2**k and all(middle-x in left for x in left)
    minima = [min(runs(x, n-x, 2) for x in A if n-x in A) for n in targets]
    assert set(minima) == {s}
    print(f"site dictionaries: {len(targets)} targets, every representation has run >= {min(minima)};"
          f" {sum(middle-x in A for x in A)} pairs at the cube sum")


def check_sparse_splits():
    # Test the high-window split directly, including nonsparse targets.
    for j, s, max_base, min_weight in [(12, 6, 5, 2), (16, 8, 7, 2), (28, 10, 8, 2)]:
        count = 0
        for H in range(1 << s, 2 << s):
            for lo in {0, 1, (1 << (j-s))-1}:
                n = (H << (j-s)) + lo
                for u in range(1 << (s-2), 1 << (s-1)):
                    x = u << (j-s)
                    if all(min(len(support(v, d)) for v in (x, n-x)) >= min_weight
                           for d in range(2, max_base+1)):
                        assert runs(x, n-x, 2) <= s
                        break
                else:
                    raise AssertionError(n)
                count += 1
        print(f"high-window splits j={j} s={s} bases=2..{max_base}: {count}/{count}")
    X, m, threshold = 1024, 46, 2
    for shift in range(X//2+1):
        left = [X+shift+r for r in range(m)]
        right = [X-shift+m*q for q in range((2*X-1)//m+1)]
        if all(len(support(v, d)) >= threshold for d in (2, 3, 4) for v in left+right):
            assert set(range(2*X, 4*X)) <= {a+b for a in left for b in right}
            print(f"completion X={X} shift={shift} tested on 2048 consecutive targets")
            break
    else:
        raise AssertionError("no admissible translation")


if __name__ == "__main__":
    check_windows()
    check_fixed_length_counterexample()
    check_census()
    check_boxes()
    check_long_cube()
    check_sparse_splits()
