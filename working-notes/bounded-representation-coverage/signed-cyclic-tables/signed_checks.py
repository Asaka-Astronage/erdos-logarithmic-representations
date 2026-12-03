"""Check finite signed difference counting and the four-end character obstruction."""
from itertools import product
from random import Random


def digits(p):
    g = next(i for i in range(2,p) if len({pow(i,j,p) for j in range(p-1)}) == p-1)
    return g,[n for n in range(p*(p-1)) if pow(g,n,p) == n % p]


def sign_identity(p):
    g,d = digits(p)
    m = p*(p-1)
    endpoints = {(x-y)%m:(x%p,y%p) for x in d for y in d if x!=y}
    assert len(endpoints) == (p-1)*(p-2)
    squares = {x*x%p for x in range(1,p)}
    def chi(x):
        return 1 if x in squares else -1
    checks = disjoint = 0
    for shift in range(1,m):
        for s,(x,y) in endpoints.items():
            if (s-shift)%m not in endpoints:
                continue
            z,w = endpoints[(s-shift)%m]
            factor = pow(g,-shift,p)
            assert (z*y-factor*x*w)%p == 0
            assert chi(x)*chi(y)*chi(z)*chi(w) == chi(factor)
            if chi(factor) == -1 and x in squares and y not in squares:
                assert z not in squares or w in squares
                disjoint += 1
            checks += 1
    print('endpoint identity',p,checks,'incompatible red-blue hits checked',disjoint)


def signed(p, labels, exhaustive):
    _,d = digits(p)
    m = p*(p-1)
    rng = Random(100*p+len(labels))
    L = {(a-b)%m:i for i,a in enumerate(d) for b in d if a!=b}
    forbidden = {(hi-hj+sign*(a+b))%m for sign,hi in labels for other,hj in labels
                 if sign!=other for a in d for b in d}
    if exhaustive:
        choices = product(range(-1,len(labels)),repeat=len(d))
    else:
        choices = ([rng.randrange(-1,len(labels)) for _ in d] for _ in range(300))
    cases = masked_used = marked_same = 0
    for assignment in choices:
        points = []
        diffs = set()
        for index,label in enumerate(assignment):
            if label == -1:
                continue
            s,h = labels[label]
            value = (h+s*d[index])%m + m*((index+label)%2)
            fresh = {abs(value-a) for a,_,_ in points}
            if 0 in fresh or len(fresh)!=len(points) or fresh & diffs:
                if exhaustive:
                    break
                continue
            diffs.update(fresh)
            points.append((value,label,index))
        else:
            cases += 1
            for width in (m//5,m//2):
                actual = {a-b:(i,k,j,l) for a,i,k in points for b,j,l in points if 0<a-b<width}
                # Candidates inside Omega can only have same-sign actual differences.
                inside = {v for v in range(1,width) if v not in forbidden}
                masked_used += len(inside & actual.keys())
                assert all(labels[actual[v][0]][0]==labels[actual[v][2]][0] for v in inside & actual.keys())
                for label,(s,_) in enumerate(labels):
                    marks = {k for a,i,k in points if i == label and 2*a < 3*m}
                    candidates = {v for v in range(1,width) if L.get(v) in marks}
                    own = set()
                    cross = set()
                    for v,(i,k,j,l) in actual.items():
                        if i == j:
                            index = k if labels[i][0]==1 else l
                            assert L.get(v) == index
                            if index in marks:
                                assert i == label
                                own.add(v)
                        elif labels[i][0]==labels[j][0] and L.get(v) in marks:
                            cross.add(v)
                    assert not own & cross and (own|cross)<=candidates
                    marked_same += len(own)
    print('signed',p,labels,'Sidon cases',cases,'masked used',masked_used,'marked same-label',marked_same)


if __name__ == '__main__':
    for prime in (5,7,11,17):
        sign_identity(prime)
    for prime in (5,7,19,31):
        for labels in ([(1,2),(-1,3)],[(1,0),(1,2),(-1,5)]):
            signed(prime,labels,prime<=7)
