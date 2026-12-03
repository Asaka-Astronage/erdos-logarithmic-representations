"""Direct integer tests of prescribed levels across both windows."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from random import Random
from patterns import patterns, sidon_indices, upper


def toy(h=6,m=12):
    q = 10*h
    W = 3*(3*m)**2+1
    labels = [i+W*i*i+W*W*i**3 for i in range(3*m+1)]
    triples = {sum(v) for v in combinations_with_replacement(labels,3)}
    assert len(triples) == (3*m+1)*(3*m+2)*(3*m+3)//6
    G = 100*q*(labels[-1]+1)
    H = G
    shapes = patterns(h)
    tags = sidon_indices(len(shapes)+1)
    delta = G*tags[-1]+2*H
    p = 31
    step = 1+2*delta//p
    Z0 = [(2*p*i+(i*i)%p)*step for i in range(p)]
    L = 20*G*(100*(Z0[-1]+delta)//(20*G)+1)
    starts = [2*L-H, 13*L//5, 3*L]
    aux = [[start+q*labels[1+j*m+i] for i in range(m)] for j,start in enumerate(starts)]
    blocks = [2*L+G*t+x for t,shape in zip(tags[1:],shapes) for x in shape]
    Z = [9*L//4+z for z in Z0]
    assert all(z2-z1>delta for z1,z2 in zip(Z,Z[1:]))
    assert 100*Z[-1]<228*L
    return L,H,aux,blocks,Z


def run():
    L,H,aux,blocks,Z = toy()
    high = set(blocks+Z+sum(aux,[]))
    # For a fixed old low x, an unwanted mixed collision at n!=s means
    # s-x = d + bprime - b with b!=d. Count distinct candidate d.
    core = set(blocks + sum(aux,[]))
    largest_ban = 0
    tested_values = 0
    for group in aux:
        possibilities = {}
        for d in group:
            for b in core - {d}:
                for bprime in core:
                    possibilities.setdefault(d+bprime-b,set()).add(d)
        largest_ban = max(largest_ban,max(map(len,possibilities.values())))
        tested_values += len(possibilities)
    assert largest_ban <= 2
    print('off-target mixed collision, group/value cases',tested_values,'max banned',largest_ban)
    U = upper(high)
    assert max(U.values())<=4
    assert all(u<=1 for n,u in U.items() if 2*L<=n<4*L)
    intrinsic = next(n for n,u in sorted(U.items()) if u==1 and 2*L<=n<4*L)
    # Include an intrinsic high pair, the final integer, boundary points and
    # the interval proved to contain many simultaneous holes.
    tests = sorted({L,L+1,2*L-3*H,2*L-2*H-1,2*L-1,2*L,2*L+1,
                    27*L//10,17*L//5,4*L-1,intrinsic})
    print('two windows, integer toy: L',L,'H',H,'high',len(high),
          'global peak',max(U.values()),'I2 intrinsic',sum(1 for n in U if 2*L<=n<4*L))
    rng = Random(20261203)
    strata = Counter()

    def solve(goals):
        X = set()
        counts = U.copy()
        def insert(extra, target):
            if len(set(extra))!=len(extra) or any(x in X or not 0<=x<L for x in extra):
                return False
            delta = Counter(a+b for a in extra for b in high | X)
            delta.update(a+b for a,b in combinations(extra,2))
            if delta[target]!=1:
                return False
            if any(counts[n]+c>goals.get(n,4) for n,c in delta.items()):
                return False
            counts.update(delta)
            X.update(extra)
            return True
        for s in sorted(goals,key=lambda n:(n<2*L-H//2,n)):
            while counts[s]<goals[s]:
                if s>=2*L-H//2:
                    group = aux[0 if s<27*L//10 else 1 if s<17*L//5 else 2]
                    success = any(insert((s-y,),s) for y in group)
                else:
                    lo,hi = s-L+1,(s-1)//2
                    success = False
                    for _ in range(500):
                        a = rng.randrange(lo,hi+1)
                        if insert((a,s-a),s):
                            success = True
                            break
                if not success:
                    return None
        direct = upper(high | X)
        assert direct==counts and max(direct.values())<=4
        assert all(direct[n]==v for n,v in goals.items())
        return len(X)

    for k in (1,2,3):
        total = passed = largest = 0
        for S in combinations(tests,k):
            for values in product((1,4),repeat=k):
                total += 1
                size = solve(dict(zip(S,values)))
                if size is not None:
                    passed+=1
                    largest=max(largest,size)
                    strata[k,values.count(4)] += 1
        print('k',k,'tested',total,'found',passed,'largest low',largest,
              'by number of level-4 demands',[strata[k,j] for j in range(k+1)])
        assert passed==total


if __name__=='__main__':
    run()
