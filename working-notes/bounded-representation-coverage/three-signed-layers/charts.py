"""Test the coordinate identities against group convolutions and both axis charts."""
from itertools import product


def check(p):
    inv = [0]+[pow(x, -1, p) for x in range(1, p)]
    field = range(1, p)
    group = list(product(field, range(p)))
    squares = {x*x % p for x in range(p)}
    red = {x for x in field if (x*x+2*x+3) % p < (p+1)//2}
    blue = set(field)-red

    def add(g, h):
        return g[0]*h[0] % p, (g[1]+h[1]) % p

    def neg(g):
        return inv[g[0]], -g[1] % p

    def same(z, shift, sign):
        t, v = add(z, neg(shift))
        return ((v*v-4*(t if sign == 1 else inv[t])) % p) in squares

    def trial(pos, neg_shifts, axis):
        centres = {add(i, j) for i in pos for j in neg_shifts}
        pos_sums = {add(i,j) for i in pos for j in pos}
        neg_sums = {add(i,j) for i in neg_shifts for j in neg_shifts}
        rp = {add(i,(x,x)) for i in pos for x in red}
        bp = {add(j,neg((y,y))) for j in neg_shifts for y in blue}
        pts = rp | bp
        actual = {add(i,j) for i in pts for j in pts}
        mixed = {add(i,j) for i in rp for j in bp}
        same_full = set()
        for shifts, use_negative in ((pos,False),(neg_shifts,True)):
            full = {add(i, neg((x,x)) if use_negative else (x,x))
                    for i in shifts for x in field}
            same_full.update(add(i,j) for i in full for j in full)
        survivors = hits = forced = 0
        predicted_mixed = set()
        for z in group:
            t, v = z
            avoid = not (any(same(z,s,1) for s in pos_sums)
                         or any(same(z,s,-1) for s in neg_sums))
            assert avoid == (z not in same_full)
            survivors += avoid
            pairs = []
            for u, b in centres:
                if t == u:
                    assert all(add((u,b),add((x,x),neg((y,y)))) != z
                               for x in red for y in blue)
                    continue
                y = u*(v-b)*inv[(t-u) % p] % p
                x = t*(v-b)*inv[(t-u) % p] % p
                if not y:
                    assert x == 0
                    continue
                assert add((u,b),add((x,x),neg((y,y)))) == z
                pairs.append((x,y))
                if x in red and y in blue:
                    predicted_mixed.add(z)
                    hits += avoid
                if axis == 'b':
                    den = inv[(v-b) % p]
                    assert inv[y] == (t*den*inv[u]-den) % p
                    assert inv[x] == (-den*inv[t]*u+den) % p
                if axis == 'u':
                    den = inv[(t-u) % p]
                    assert y == (-u*den*b+u*den*v) % p
                    assert x == (-t*den*b+t*den*v) % p
            if avoid and (all(y in red for x,y in pairs) or all(x in blue for x,y in pairs)):
                assert z not in actual
                forced += 1
        assert mixed == predicted_mixed
        holes = len(group)-len(actual)
        assert holes >= survivors-hits and holes >= forced
        return (len(centres), survivors, hits, forced, holes)

    print('p',p,'red',len(red),'(distinct mixed,normal gaps,mixed hits with repetition,forced holes,holes)')
    for axis, pos, ns in [
        ('free',[(1,0),(2,1)],[(3,2)]),
        ('b',[(1,1),(2,1),(3,1)],[(1,2),(4,2)]),
        ('u',[(2,0),(2,1),(2,3)],[(3,2),(3,5)])]:
        print(axis,trial(pos,ns,axis))


if __name__ == '__main__':
    for prime in (7, 11, 17, 31, 61, 101):
        check(prime)
