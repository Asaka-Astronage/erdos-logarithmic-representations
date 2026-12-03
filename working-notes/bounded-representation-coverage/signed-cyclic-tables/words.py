"""Check the four-step operator, including its adjoints, and compare branch divisors.

Low-to-high polynomial coefficients represent even-degree homogeneous binary forms
after setting the second homogeneous variable to 1. Missing leading terms keep
their homogenizing degree when a projective transformation is substituted.
"""
from collections import defaultdict
from itertools import product
from math import comb
from random import Random


def trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def multiply(a, b, p):
    result = [0]*(len(a)+len(b)-1)
    for i, c in enumerate(a):
        for j, d in enumerate(b):
            result[i+j] += c*d
    return trim([v % p for v in result])


def power_linear(k, h, n, p):
    return [comb(n, i)*pow(k, i, p)*pow(h, n-i, p) % p for i in range(n+1)]


def pullback(coeff, degree, g, p):
    a,b,c,d = g
    result = [0]*(degree+1)
    for i,v in enumerate(coeff):
        if v:
            term = multiply(power_linear(a,b,i,p), power_linear(c,d,degree-i,p), p)
            for j,w in enumerate(term):
                result[j] += v*w
    return trim([v % p for v in result])


def normal(g, p):
    h = next(v % p for v in g if v % p)
    return tuple(v*pow(h,-1,p) % p for v in g)


def compose(g, h, p):
    a,b,c,d = g
    e,f,i,j = h
    return normal((a*e+b*i,a*f+b*j,c*e+d*i,c*f+d*j),p)


def inverse(g,p):
    a,b,c,d = g
    return normal((d,-b,-c,a),p)


def geometrically_square(a,p):
    # Work down from the highest coefficient of the monic polynomial.
    a = [v*pow(a[-1],-1,p) % p for v in a]
    if len(a)%2 == 0:
        return False
    n = (len(a)-1)//2
    root = [0]*n+[1]
    for i in range(n-1,-1,-1):
        known = sum(root[k]*root[n+i-k] for k in range(i+1,n))
        root[i] = (a[n+i]-known)*pow(2,-1,p) % p
    return multiply(root,root,p) == a


def action(g,y,p):
    a,b,c,d = g
    n,v = (a,c) if y == p else (a*y+b,c*y+d)
    return n*pow(v,-1,p) % p if v % p else p


def chi(v,p):
    if v % p == 0:
        return 0
    return 1 if pow(v,(p-1)//2,p) == 1 else -1


def evaluate(coeff,degree,y,p):
    if y == p:
        return coeff[degree] if len(coeff) == degree+1 else 0
    return sum(c*pow(y,i,p) for i,c in enumerate(coeff)) % p


def raw_product(g,h):
    a,b,c,d = g
    e,f,i,j = h
    return (a*e+b*i,a*f+b*j,c*e+d*i,c*f+d*j)


def tail_regular(tail,u,b,p):
    mats = [(u*x,-u*x*(b+x),1,-u*x) for x in tail]
    rows = []
    for derivative in (-1,0,1,2):
        g = (1,0,0,1)
        for i,(x,m) in enumerate(zip(tail,mats)):
            g = raw_product((u,-u*(b+2*x),0,-u) if i == derivative else m,g)
        rows.append([v%p for v in g])
    for j in range(4):
        k = next((k for k in range(j,4) if rows[k][j]),None)
        if k is None:
            return False
        rows[j],rows[k] = rows[k],rows[j]
        for k in range(j+1,4):
            mult = rows[k][j]*pow(rows[j][j],-1,p)
            rows[k] = [(a-mult*v)%p for a,v in zip(rows[k],rows[j])]
    return True


def gcd(a,b,p):
    while b != [0]:
        inv = pow(b[-1],-1,p)
        while a != [0] and len(a) >= len(b):
            shift = len(a)-len(b)
            lead = inv*a[-1]
            a = trim(a[:shift]+[(v-lead*w)%p for v,w in zip(a[shift:],b)])
        a,b = b,a
    return [v*pow(a[-1],-1,p)%p for v in a]


def trial(p,u,b, signs):
    # q=(1,0), q0=(1/u,-b). Also try pure multiplicative and pure additive shifts.
    matrices = {}
    rows = {}
    degree = sum(4 if positive else 2 for positive,_,_ in signs)
    for x in range(1,p):
        matrix = (u*x,-u*x*(b+x),1,-u*x)
        if (matrix[0]*matrix[3]-matrix[1]*matrix[2]) % p == 0:
            continue
        matrices[x] = normal(matrix,p)
        coeff = [1]
        for positive,a,c in signs:
            h = (x-c) % p
            if positive:
                part = [0,-4*x*pow(a,-1,p),h*h,-2*h,1]
            else:
                part = [h*h, -2*h-4*a*pow(x,-1,p), 1]
            coeff = multiply(coeff,[k%p for k in part],p)
        rows[x] = coeff
        for y in range(1,p):
            t,v = x*pow(y,-1,p) % p,(x-y) % p
            exact = 1
            for positive,a,c in signs:
                delta = (v-c)**2-4*(t*pow(a,-1,p) if positive else a*pow(t,-1,p))
                exact *= chi(delta,p)
            assert exact == chi(evaluate(coeff,degree,y,p),p)
    by_matrix = {g:x for x,g in matrices.items()}
    identity = (1,0,0,1)
    rng = Random(719+p+u+b)
    generic = [rng.choice(list(matrices)) for _ in range(4)]
    targets = {identity, matrices[generic[0]]}
    g = identity
    for x in generic:
        g = compose(matrices[x],g,p)
    targets.add(g)
    words = defaultdict(list)
    for seq in product(matrices,repeat=3):
        prefix = identity
        for x in seq:
            prefix = compose(matrices[x],prefix,p)
        inv = inverse(prefix,p)
        for g in targets:
            last = by_matrix.get(compose(g,inv,p))
            if last is not None:
                words[g].append(seq+(last,))
    comparisons = squares = identities = clean_pairs = clean_squares = 0
    for g in sorted(targets):
        bucket = words[g]
        if not bucket:
            continue
        paths = rng.sample(bucket,min(len(bucket),24))
        polynomials = []
        clean_polys = []
        for seq in paths:
            coeff = [1]
            prefix = identity
            for j,x in enumerate(seq):
                nxt = compose(matrices[x],prefix,p)
                coeff = multiply(coeff,pullback(rows[x],degree,prefix if j%2==0 else nxt,p),p)
                prefix = nxt
            assert prefix == g
            # For these trials the first positive factor has (a,c)=(1,0).
            # Its root curve in the first input is y*(x-y)^2-4*x=0.
            x = seq[0]
            branch = [(-4*x)%p,x*x%p,(-2*x)%p,1]
            derivative = [i*v%p for i,v in enumerate(coeff) if i]
            branch_derivative = [i*v%p for i,v in enumerate(branch) if i]
            branch_is_separable = gcd(branch,branch_derivative,p) == [1]
            common = gcd(branch,coeff,p)
            repeated = gcd(common,trim(derivative),p)
            if branch_is_separable and tail_regular(seq[1:],u,b,p) and len(common) > len(repeated):
                clean_polys.append(coeff)
            for start in range(p+1):
                w,y = 1,start
                for j,x in enumerate(seq):
                    z = action(matrices[x],y,p)
                    w *= chi(evaluate(rows[x],degree,y if j%2==0 else z,p),p)
                    y = z
                assert y == action(g,start,p)
                assert w == chi(evaluate(coeff,4*degree,start,p),p)
                identities += 1
            polynomials.append(coeff)
        for i,a in enumerate(polynomials):
            assert geometrically_square(multiply(a,a,p),p)
            for h in polynomials[:i]:
                comparisons += 1
                squares += int(geometrically_square(multiply(a,h,p),p))
        for i,a in enumerate(clean_polys):
            for h in clean_polys[:i]:
                clean_pairs += 1
                clean_squares += int(geometrically_square(multiply(a,h,p),p))
    print('p,u,b,signs',p,u,b,signs,'fibre sizes', sorted(len(words[g]) for g in targets),
          'word-position checks',identities,'square products / distinct sampled pairs', squares,comparisons,'regular tail and simple surviving branch',clean_squares,clean_pairs)


if __name__ == '__main__':
    for prime in (11,17,23):
        for u,b in ((1,2),(2,0),(3,2)):
            trial(prime,u,b,((True,1,0),(False,2,1)))
