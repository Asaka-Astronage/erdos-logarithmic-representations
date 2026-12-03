"""Check the two independent projection tests and ordinary-bin thinning on finite groups."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from math import gcd, isqrt
from random import Random


def sumset(A, q):
    return {(x+y) % q for x in A for y in A}


def unique_rows(B, q):
    rows = defaultdict(list)
    for a, b in combinations_with_replacement(B, 2):
        rows[(a+b) % q].append((a, b))
    return {r: row[0] for r, row in rows.items() if len(row) == 1}


def lower_projection():
    tag = [(0,1,3,4), (1,2,3,4,7)]
    assert all(sumset(T,9) == set(range(9)) for T in tag)
    assert all((a+b) % 9 for a in tag[0] for b in tag[1])
    p, q = 7, 11
    B = [(0,1,2,4), (0,1,3,4,5)]
    assert sumset(B[0],p) == set(range(p)) and sumset(B[1],q) == set(range(q))
    mm = 9*p*q
    role = [{a for a in range(mm) if a % p in B[0] and a % q in B[1] and a % 9 in T}
            for T in tag]
    assert all(len(sumset(T,mm)) == mm for T in role)
    assert all((a+b)%9 for a in role[0] for b in role[1])
    saved = [unique_rows(B[0],p),unique_rows(B[1],q)]
    tested = exact = strict = largest = 0
    # Exhaust all active-coordinate masks; inactive coordinates keep every allowed point.
    for u in range(1 << len(B[0])):
        p0 = {a for i,a in enumerate(B[0]) if u >> i & 1}
        miss_p = set(range(p))-sumset(p0,p)
        for v in range(1 << len(B[1])):
            p1 = {a for i,a in enumerate(B[1]) if v >> i & 1}
            miss_q = set(range(q))-sumset(p1,q)
            # The other coordinate is a full cyclic basis in each role.
            holes = {n for n in range(0,mm,9) if n%p in miss_p and n%q in miss_q}
            assert len(holes) == len(miss_p)*len(miss_q)
            if (u*32+v) % 17 == 0:
                S={a for a in role[0] if a%p in p0}|{a for a in role[1] if a%q in p1}
                assert holes == set(range(0,mm,9))-sumset(S,mm)
                exact += 1
            tested += 1
            largest=max(largest,len(holes))
    # Now thin *individual integers* in both roles. Weak fibers may be nonempty.
    rng = Random(881203)
    for j in range(75):
        left  = {a for a in sorted(role[0]) if rng.randrange(12)<2+j%6}
        right = {a for a in sorted(role[1]) if rng.randrange(12)<2+(3*j)%7}
        c = [Counter(a%p for a in left),Counter(a%q for a in right)]
        weak = [{a for a in B[i] if c[i][a] <= (2+j%4)} for i in (0,1)]
        side = [{r:ab for r,ab in saved[i].items() if weak[i].intersection(ab)}
                for i in (0,1)]
        rectangle = {n for n in range(0,mm,9) if n%p in side[0] and n%q in side[1]}
        assert len(rectangle) == len(side[0])*len(side[1])
        bound = sum(c[i][a]*c[i][b] for i in (0,1) for a,b in side[i].values())
        # Taking the tag-zero products gives the more precise version of the same charge.
        exact_supply = sum((a+b)%mm in rectangle for T in (left,right)
                           for a,b in combinations_with_replacement(sorted(T),2))
        assert exact_supply <= bound
        hole = rectangle-sumset(left|right,mm)
        assert len(hole) >= len(rectangle)-exact_supply
        strict += bool(rectangle and hole)
    return role, mm, (tested,exact,largest,strict,len(saved[0]),len(saved[1]))


def average_bins(role, mm):
    W = isqrt(mm)
    units=[d for d in range(mm) if gcd(d,mm)==1]
    for E in role:
        lhs = 0
        for d in units:
            bins=Counter(((d*a)%mm)//W for a in E)
            lhs += sum(k*(k-1) for k in bins.values())
        # Pr(close for one pair) <= 2 W/phi(mm), also for nonunit differences.
        assert lhs <= 2*W*len(E)*(len(E)-1)
        print("full common-unit orbit",len(E),len(units),"ordered bin collisions",lhs)
    orbits = 0
    for delta in range(1,mm):
        near=sum(min(d*delta%mm,(-d*delta)%mm)<=W for d in units)
        assert near<=2*W
        orbits += 1
    for width in (W,3*W,6*W):
        ratios = []
        for E in role:
            sum_sq = 0
            for d in units:
                marks = [0]*mm
                for a in E:
                    marks[d*a % mm] = 1
                prefix = [0]
                for flag in marks+marks:
                    prefix.append(prefix[-1]+flag)
                sum_sq += sum((mm*(prefix[i+width]-prefix[i])-len(E)*width)**2
                              for i in range(mm))
            # Var Z / E Z over every common affine placement of the chosen interval.
            den = len(units)*mm*mm*len(E)*width
            assert sum_sq <= 81*den
            ratios.append(round(sum_sq/den,6))
        print("width, two affine variance/mean ratios",width,ratios)
    return orbits


if __name__ == "__main__":
    R, M, stats=lower_projection()
    print("projection masks, independent sumset checks, maximum tag-zero holes,"
          " nonempty individual-thinning rectangles with holes, unique rows",stats)
    print("nonzero difference orbits checked",average_bins(R,M))
