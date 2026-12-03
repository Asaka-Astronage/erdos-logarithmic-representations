"""Verify forced holes with both CRT coordinates varying and with polynomial colour rules."""
from itertools import product
from cyclic import digits


def trial(p):
    inv = [0]+[pow(v,-1,p) for v in range(1,p)]
    chi = [0]+[1 if pow(v,(p-1)//2,p) == 1 else -1 for v in range(1,p)]
    g = next(i for i in range(2,p) if len({pow(i,j,p) for j in range(p-1)}) == p-1)
    def crt(h):
        return (pow(g,h,p),h%p)
    pos = (0,1)
    neg = (0,3)
    centres = [crt(i+j) for i,j in product(pos,neg)]
    normals = [(crt(n),s) for group,s in [(pos,1),(neg,-1)]
               for n in {i+j for i in group for j in group}]
    d = digits(p)
    for baseline_red in (True,False):
        def is_red(x):
            # A split polynomial and a quadratic with p-dependent splitting type.
            key = (chi[x*(x+1)%p], chi[(x*x+3)%p])
            return (key == (1,1)) == baseline_red
        red = {x for x in range(1,p) if is_red(x)}
        points = {(h+digit) % (p*(p-1)) for digit in d if digit % p in red for h in pos}
        points |= {(h-digit) % (p*(p-1)) for digit in d if digit % p not in red for h in neg}
        represented = {(i+j) % (p*(p-1)) for i in points for j in points}
        forced = 0
        for n in range(p*(p-1)):
            t,v = crt(n)
            if any(t == u or v == b for u,b in centres):
                continue
            if any(chi[((v-b)**2-4*(t*inv[u] if s==1 else u*inv[t])) % p] != -1
                   for (u,b),s in normals):
                continue
            scales = [(u if baseline_red else t)*inv[(t-u)%p] % p for u,b in centres]
            if not all(chi[a] == 1 for a in scales):
                continue
            endpoints = [a*(v-b)%p for a,(u,b) in zip(scales,centres)]
            if all((x in red) == baseline_red for x in endpoints):
                assert n not in represented
                forced += 1
        print(p,'baseline red',baseline_red,'red count',len(red),'forced',forced,
              'all holes',p*(p-1)-len(represented),flush=True)


if __name__ == '__main__':
    for p in (31,83,167,251,503):
        trial(p)
