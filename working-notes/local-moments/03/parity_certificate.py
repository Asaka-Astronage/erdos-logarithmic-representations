"""Compressed rational quadratic Farkas rows for ordered cap 2."""
from fractions import Fraction as F


def dyadic_targets(start, end):
    return [2**j-1 for j in range(1, (end+1).bit_length())
            if start <= 2**j-1 <= end]


def guaranteed_size(start):
    first = start.bit_length()  # ceil(log2(start+1))
    last = first + start + 3
    h = 1 << (last+2)
    return h*(4*(last+2)+16), h


def constant(start, end, h):
    """Exact constant after summing all rows, using the even high-sum tail."""
    t = F(h-1, h)
    x = t*t
    k = end//2+1
    length = end-k+1
    tail = 2*x**k*(length*(1-x)-x+x**(length+1))/(1-x)**2
    early_even_count = (start+1)//2
    early = 2*(1-x**early_even_count)/(1-x)
    covered = 2*(-t)**start*(1-(-t)**(end-start+1))/(1+t)
    lower = 1+sum(x**s for s in dyadic_targets(start, end))
    return tail+early+covered-lower
