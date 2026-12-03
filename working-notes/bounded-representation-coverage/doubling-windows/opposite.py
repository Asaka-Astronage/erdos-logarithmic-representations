"""Exhaust all two-colourings of a Ruzsa table and all nonzero shifts of its copy."""
from itertools import product
from curves import primitive


def residue_mask(values, m):
    return sum(1 << a for a in {v % m for v in values})


def scan(p):
    m = p*(p-1)
    g = primitive(p)
    digits = [i+(p-1)*((i-pow(g,i,p)) % p) for i in range(p-1)]
    limit = (1 << m)-1

    def rotate(bits, h):
        h %= m
        return ((bits << h) & limit) | (bits >> (m-h))

    best = m
    for assignment in range(1 << len(digits)):
        x = [v for i,v in enumerate(digits) if assignment & (1 << i)]
        y = [-v for i,v in enumerate(digits) if not assignment & (1 << i)]
        a = residue_mask((i+j for i,j in product(x,repeat=2)), m)
        b = residue_mask((i+j for i,j in product(y,repeat=2)), m)
        k = residue_mask((i+j for i,j in product(x,y)), m)
        assert (a|b|k).bit_count() <= (p-1)*p//2
        for h in range(1,m):
            occupied = a | rotate(a,h) | rotate(a,2*h) | b | k | rotate(k,h)
            if p <= 7:
                table = x+y+[(v+h) % m for v in x]
                assert occupied == residue_mask((i+j for i,j in product(table,repeat=2)), m)
            holes = m-occupied.bit_count()
            if holes < best:
                best = holes
                witness = assignment,h
    print('p',p,'m',m,'cases',(1 << len(digits))*(m-1),
          'min holes',best,'mask,shift',witness,flush=True)


if __name__ == '__main__':
    for prime in (5,7,11,13,17):
        scan(prime)
