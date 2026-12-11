"""A conic-tangent example with a Laurent pole and rational speed zeros."""
from array import array
from itertools import product
import os
os.environ["OMP_NUM_THREADS"] = "1"


def check(p):
    def mul(z, w):
        a,b = z
        c,d = w
        return ((a*c-3*b*d) % p, (a*d+b*c) % p)

    def normalize(z):
        a,b = z
        return (1, b*pow(a,-1,p)%p) if a else (0,1)

    def multiply(f, g):
        h = [0]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g):
                h[i+j] += a*b
        return [a % p for a in h]

    # h(t+s)^3 with s^2=-3, in increasing powers of t.
    base = [(0,-3),(-9,0),(0,3),(1,0)]
    classes, colors, representatives = set(), [], []
    for h in [(1,b) for b in range(p)] + [(0,1)]:
        tangent_class = {normalize(mul(h,mul(mul((t,1),(t,1)),(t,1)))) for t in range(p)}
        if not classes.isdisjoint(tangent_class):
            continue
        classes.update(tangent_class)
        representatives.append(h)
        coeff = [mul(h,z) for z in base]
        A, B = zip(*coeff)
        coordinates = [multiply(A,A),multiply(A,B),multiply(B,B)]
        points = []
        for t in range(1,p):
            def coordinate(f):
                return sum(c*(pow(t,j+1,p)*pow(j+1,-1,p)
                              -pow(t,j-7,p)*pow(j-7,-1,p))
                           for j,c in enumerate(f)) % p
            points.append(tuple(map(coordinate,coordinates)))
        colors.append(points)
        if len(colors)==3:
            break
    assert len(colors)==3 and len(classes)==p+1
    counts = array("I",[0])*(p**3)
    for a,b,c in product(*colors):
        x=(a[0]+b[0]+c[0])%p
        y=(a[1]+b[1]+c[1])%p
        z=(a[2]+b[2]+c[2])%p
        counts[(x*p+y)*p+z]+=1
    assert sum(counts)==(p-1)**3
    print(p, representatives, sum(pow(t,8,p)==1 for t in range(1,p)),
          (p-1)**3, counts.count(0), max(counts), sum(r*r for r in counts))


if __name__=='__main__':
    print("p class_representatives speed_zeros_per_color mass misses max_R energy")
    for prime in (41,71):
        check(prime)
