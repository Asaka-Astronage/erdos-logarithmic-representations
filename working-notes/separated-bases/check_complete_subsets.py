"""Independent finite integer checks for the outside period and the square-root window."""
from bisect import bisect_left, bisect_right
from collections import defaultdict
from itertools import combinations_with_replacement
from math import isqrt
from random import Random

from check_protected_menus import parents


def fibers(values, modulus):
    rows = defaultdict(list)
    for a,b in combinations_with_replacement(values,2):
        rows[(a+b)%modulus].append((a,b))
    return rows


def irredundant(values, modulus):
    kept = set(values)
    for a in sorted(values):
        other = sorted(kept-{a})
        if len(fibers(other,modulus)) == modulus:
            kept.remove(a)
    return sorted(kept)


def run():
    rng = Random(307747)
    p0, P, V0 = 59, 6, 128
    M0, M = p0*p0, P*P
    S = irredundant(parents(p0),M0)
    outer = fibers(S,M0)
    B = sorted(a for a in range(M) if a%4 in (0,1,2) and a%9 in (0,1,3,4))
    assert len(fibers(B,M)) == M
    other = sorted((-a)%M for a in B)
    primary = [fibers(B,M),fibers(other,M)]
    period = P*V0//100
    def shift(z):
        return P*((z//p0)%period)
    found = []
    domains = []
    for j, inner in enumerate((B,other)):
        V = (4**j)*V0
        d_set = tuple(range((40*V+99)//100,61*V//100+1))
        h = {a+b for a in d_set for b in d_set}
        full = {z+M0*(b+M*d+shift(z)) for z in S for b in inner for d in d_set}
        found.append(full)
        Y = M0*M*V
        domains.append(Y)
        n_samples = [Y, (26*Y-1)//25]+[rng.randrange(Y,(26*Y+24)//25) for _ in range(160)]
        assert all(40*Y <= 100*a <= 63*Y for a in full)
        for n in n_samples:
            r = n%M0
            # Only one low pair is needed for constructive coverage.
            # The (very small) high menu here is enumerated before choosing a witness.
            ok = False
            for z,z2 in outer[r]:
                k=(n-z-z2)//M0-shift(z)-shift(z2)
                for b,b2 in primary[j][k%M]:
                    top=(k-b-b2)//M
                    if top in h:
                        u=next(u for u in d_set if top-u in d_set)
                        a=z+M0*(b+M*u+shift(z))
                        assert a in full and n-a in full
                        ok=True
                        break
                if ok:break
            assert ok
        # The ordinary interval window: fix an outside physical row, recover the
        # inner residue modulo P, then fix a top point and one folding interval.
        ordered=sorted(full)
        direct=0; largest_bins=0
        for x in rng.sample(ordered,min(200,len(ordered))):
            width=isqrt(x)
            actual=ordered[bisect_left(ordered,x):bisect_right(ordered,x+width)]
            expected=[]
            for L in range(x//M0,(x+width)//M0+1):
                candidates=[b for b in inner if b%P==L%P]
                largest_bins=max(largest_bins,len(candidates))
                for b in candidates:
                    for d in d_set:
                        rem=L-b-M*d
                        if rem<0 or rem%P or rem//P>=period:continue
                        rem//=P
                        for k in range(rem,p0,period):
                            for z in S[bisect_left(S,k*p0):bisect_left(S,(k+1)*p0)]:
                                a=z+M0*L
                                if x<=a<=x+width:expected.append(a)
            assert sorted(expected)==actual
            direct=max(direct,len(actual))
        print("physical band",j,"points",len(full),"coverage samples",len(n_samples),
              "window inversions",200,"sample max",direct,"max inner residues",largest_bins)
    unique = {r:row[0] for r,row in outer.items() if len(row)==1}
    assert unique
    all_points=found[0]|found[1]
    unique_samples=0
    for _ in range(300):
        r=rng.choice(sorted(unique));z,z2=unique[r]
        N=rng.randrange(domains[0]//M0,3*domains[1]//M0)
        n=M0*N+r
        offsets={(a+b)//M0+shift(a)+shift(b) for a,b in outer[r]}
        assert offsets=={(z+z2)//M0+shift(z)+shift(z2)}
        if unique_samples < 24:
            for a in all_points:
                if n-a in all_points:
                    assert {a%M0,(n-a)%M0}=={z,z2}
            unique_samples+=1
    print("outer modulus",M0,"outer table",len(S),"unique lower fibers",len(unique),
          "unique tested targets",300,"all-point inverse scans",unique_samples)


if __name__=="__main__":
    run()
