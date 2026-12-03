"""Check the finite list of macroscopic sums as integer linear forms."""
from itertools import combinations_with_replacement

def vector(*terms):
    return tuple(sum(t[i] for t in terms) for i in range(5))

def neg(t):
    return tuple(-x for x in t)

unit, b, r, t, f = [tuple(int(i == j) for i in range(5)) for j in range(5)]
zero = vector()
two = vector(unit, unit)
bulk = (b, vector(b,t))
finite = (two,r,vector(r,t),vector(two,t,neg(r)),vector(f,neg(r)),vector(f,neg(unit)))
high = bulk + finite
mixed = {vector(v, x) for v in high for x in (zero,unit)}
hh = {vector(a,c) for a,c in combinations_with_replacement(high,2)}
assert mixed & hh == {f}
forms = set(high) | mixed | hh | {unit, zero, t, vector(two,t), f}

def value(v, params):
    return sum(a*c for a,c in zip(v,params))

def separation(params):
    values = sorted(value(v,params) for v in forms)
    return min(y-x for x,y in zip(values, values[1:]))

PARAMS = (10000,10679,13083,15816,37869)

if __name__ == '__main__':
    types = [(i,j,vector(high[i],high[j])) for i,j in combinations_with_replacement(range(8),2)]
    duplicate = [(a[:2],b[:2]) for a,b in combinations_with_replacement(types,2)
                 if a != b and a[2] == b[2]]
    print('forms, min separation / 10000, duplicate sum types:',len(forms),separation(PARAMS),duplicate)
    assert duplicate == [((0,4),(1,3))]
    assert len(mixed) == 16
    assert separation(PARAMS) == 329
