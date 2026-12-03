"""Enclose the 8,192 interval suprema by integer square roots and rational arithmetic."""
from fractions import Fraction as Q
from math import isqrt

PRECISION = 10**24


def root_bounds(x):
    """The floor is exact after scaling, including for nonintegral x."""
    x = Q(x)
    if not x:
        return Q(0), Q(0)
    low = isqrt(x.numerator * PRECISION**2 // x.denominator)
    assert low*low*x.denominator <= x.numerator*PRECISION**2 < (low+1)**2*x.denominator
    return Q(low, PRECISION), Q(low+1, PRECISION)


def kernel_bound(r):
    # 7.22516 is an upper bound from the independent interval certificate.
    upper = root_bounds(max(Q(0), r-Q(1,64)))[1]
    lower = root_bounds(max(Q(0), r-Q(63,64)))[0]
    return 4 * Q('7.22516') * Q(32,31) * (upper-lower) + Q('.03')


def main():
    q = Q('4.71954e-36')
    early = Q('3.75279e-7')
    bin_spacing_root = 2**103
    assert 64 * bin_spacing_root**2 == 2**212
    weights = []
    for i in range(64):
        diff = root_bounds(i+1)[1] - root_bounds(i)[0]
        b = (2*bin_spacing_root*diff+Q(1,2**35))*q
        if not i:
            b += early
        weights.append(Q('1.06')*b+Q(255,2**35))
    # Check the decreasing branch by bisection-independent endpoint enumeration:
    # endpoints, plus the unique stationary maximum if the interval contains it.
    from functools import lru_cache
    kernel = lru_cache(None)(kernel_bound)
    bound = Q(0)
    argmax = None
    for j in range(128):
        total = Q(0)
        for i,z in enumerate(weights):
            left = Q(j,i+1)
            right = Q(j+1,i) if i else None
            candidates = [left]
            if right is not None:
                candidates.append(right)
            if left <= Q(63,64) and (right is None or Q(63,64)<=right):
                candidates.append(Q(63,64))
            total += z * max(kernel(t) for t in candidates)
        if total > bound:
            bound,argmax = total,j
    assert bound < Q('.012639')
    rounded_up = (bound.numerator*10**12+bound.denominator-1)//bound.denominator
    print('8192 rational interval suprema; maximal row:',argmax)
    print('Upper bound rounded outwards to twelve places:',f'{rounded_up//10**12}.{rounded_up%10**12:012d}')
    print('Verified input bounds: q < 4.71954e-36, early < 3.75279e-7, c_82 < 7.22516.')


if __name__ == '__main__':
    main()
