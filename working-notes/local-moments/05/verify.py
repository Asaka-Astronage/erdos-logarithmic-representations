"""Independent checks of atoms, shared moments, masks, transport and power series."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def load(name):
    return json.loads((HERE/name).read_text())


def r3_profile(end):
    # Expand the two numerators of round 3 as formal polynomials.
    count = end//2 + 1
    central = [Q(comb(2*j,j),4**j) for j in range(count)]
    den = sum(central[:9])
    odd_num = [Q(0)] + [c/den for c in central[:9]]
    even_num = [v/2 for v in odd_num]
    even_num[0] += 1
    even_num[1] -= Q(1,2)
    def coeff(poly, k):
        return sum(a*central[k-j] for j,a in enumerate(poly) if j<=k)
    return [coeff(odd_num if i%2 else even_num,i//2) for i in range(end+1)]


def check_atoms(atoms, p, targets, modulus=None):
    n = len(p)-1
    weights = Counter()
    total = 0
    hist = {s:Counter() for s in targets}
    for mask, mass in atoms:
        assert 0 < mask < 1<<(n+1) and mask&1 and isinstance(mass,int) and mass>0
        points = [i for i in range(n+1) if mask>>i & 1]
        pairs = Counter((a+b)%modulus if modulus else a+b for a in points for b in points)
        for s in targets:
            assert 1<=pairs[s]<=3, (mask,s,pairs[s])
            hist[s][pairs[s]] += mass
        total += mass
        for a in points:
            weights[a] += mass
        for i,j in combinations(points,2):
            weights[i,j] += mass
    assert total>0
    for i in range(n+1):
        assert weights[i]*p[i].denominator == total*p[i].numerator
        for j in range(i):
            z = p[i]*p[j]
            assert weights[j,i]*z.denominator == total*z.numerator
    return hist


def certificates():
    for points,K,M,N in [([0,2,3,7,8],2,2,9),([0,1,2,5,8,11],3,1,12)]:
        counts = Counter(i+j for i in points for j in points)
        assert all(int(s>=M)<=counts[s]<=K for s in range(1,N+1))
        print("integer positive control",K,M,N,points)
    for n in [38,39,40]:
        w = n-36
        atoms = load(f'r3_window_{n}_{w}.json')
        p = r3_profile(n)
        hist = check_atoms(atoms,p,range(37,n+1))
        print('R3 integer targets',list(hist),'atoms',len(atoms),'one/two-point checks',comb(n+2,2))
    # Alter the mass on just one atom. This keeps support feasibility but must spoil a moment.
    corrupt = list(atoms)
    mask, mass = corrupt[0]
    corrupt[0] = [mask,mass+1]
    try:
        check_atoms(corrupt,p,range(37,n+1))
    except AssertionError:
        print('single corrupted atom weight rejected')
    else:
        raise AssertionError('corrupted law accepted')
    p = [Q(1)] + [Q(2,7)]*18
    for w in [2,3]:
        data = load(f'cycle19_w{w}.json')
        assert set(data)==set(map(str,range(19)))
        for s,atoms in data.items():
            check_atoms(atoms,p,[(int(s)-j)%19 for j in range(w)],19)
        print('Z/19 width',w,'all 19 rows, atoms',sum(map(len,data.values())))
    points = [0,10,12,13]
    assert sum(1<<i for i in points) in {m for m,_ in data['6']}
    plain = Counter(i+j for i in points for j in points)
    folded = Counter((i+j)%19 for i in points for j in points)
    assert [plain[s] for s in [4,5,6]]==[0,0,0]
    assert [folded[s] for s in [4,5,6]]==[2,1,2]
    print("positive-mass cyclic atom distinguishes the three integer target sums")
    terms = load('cycle19_cut.json')
    coeff = [(sum(1<<i for i in c),v) for c,v in terms]
    numerator = sum(v * {0:49,1:14,2:4}[len(c)] for c,v in terms)
    minimum, accepted = None, 0
    # Compute four cyclic counts via a precomputed table of monomial masks.
    rows = [[(1<<i)|(1<<((s-i)%19)) for i in range(19)] for s in range(1,5)]
    for mask in range(1,1<<19,2):
        if all(1<=sum(mask & mon == mon for mon in row)<=3 for row in rows):
            accepted += 1
            value = sum(v for mon,v in coeff if mask&mon==mon)
            minimum = value if minimum is None else min(minimum,value)
    assert accepted and minimum>=0 and numerator<0
    print('Z/19 width four, all rooted masks',2**18,'allowed',accepted,
          'terms',len(terms),'minimum',minimum,'expectation',Q(numerator,49))


def gates():
    # All parity choices for two consecutive integer sums on a ten-vertex path.
    targets = [8,9]
    graph = {i:set() for i in range(10)}
    for i,j in combinations(graph,2):
        if i+j in targets:
            graph[i].add(j)
            graph[j].add(i)
    fixed = {0,4}
    wedges = [(a,v,b) for v in graph if v not in fixed
              for a,b in combinations(sorted(graph[v]-fixed),2)]
    alpha = [Q(1,2**sum(i in t for t in wedges)) for i in graph]
    near = fixed.union(*(graph[v] for v in fixed))
    parity = [(0,0,0),(0,1,1),(1,0,1),(1,1,0)]
    samples = 4**len(wedges)
    one, two = Counter(), Counter()
    for word in product(parity,repeat=len(wedges)):
        live = set(graph)
        for t,bits in zip(wedges,word):
            live.difference_update(i for i,b in zip(t,bits) if not b)
        reached = set(fixed)
        todo = list(fixed)
        while todo:
            new = (graph[todo.pop()] & live) - reached
            todo.extend(new)
            reached.update(new)
        for i in live:
            one[i]+=1
            if i not in fixed:
                assert len((live & graph[i]) - fixed)<=1
            for j in live & graph[i]:
                assert (i not in reached and j not in reached)==(i not in near and j not in near)
        two.update(combinations(sorted(live),2))
    assert all(one[i]==samples*alpha[i] for i in graph)
    assert all(two[i,j]==samples*alpha[i]*alpha[j] for i,j in combinations(graph,2))
    print('two-color masks, complete enumeration',samples,'wedges',len(wedges))


def transport():
    # One of two edges is available in each of four independent groups.
    signs = list(product(range(2),repeat=4))
    d = [Q(1,8) + Q((-1)**i,10**6) for i in range(8)]
    env = [[2*d[i] if word[i//2]==i%2 else Q(0) for i in range(8)] for word in signs]
    out = [[v/sum(row) for v in row] for row in env]
    def average(values):
        return sum(values)/len(signs)
    residual = [d[i]-average([q[i] for q in out]) for i in range(8)]
    deficit = sum(r for r in residual if r>0)
    assert deficit>0
    flow = Counter()
    for i in range(8):
        if residual[i]>=0:
            continue
        for j in range(8):
            if residual[j]<=0:
                continue
            allowed = [k for k in range(8) if k//2 not in (i//2,j//2)]
            for k in allowed:
                mass = -residual[i]*residual[j]/deficit * d[k]/sum(d[t] for t in allowed)
                flow[i,k]+=mass
                flow[k,j]+=mass
    for (i,j),amount in flow.items():
        den = average([v[i]*v[j] for v in env])
        assert den==d[i]*d[j]
        for q,v in zip(out,env):
            transfer = amount*v[i]*v[j]/den
            q[i]-=transfer
            q[j]+=transfer
    assert all(sum(q)==1 and all(0<=x<=3*b for x,b in zip(q,v)) for q,v in zip(out,env))
    assert all(average([q[i] for q in out])==d[i] for i in range(8))
    print('exact transport, branches',len(env),'columns',len(d),'initial nonzero residuals',
          sum(r!=0 for r in residual),'final zero residuals',len(d))


def diffuse_profiles():
    # Use (1-z) C(z)^2=1 and the coefficient recurrence for sqrt(1-z).
    for l in [2,3,6,12,24,48]:
        stop = 16*l+13
        central = [Q(1)]
        for i in range(1,stop//2+1):
            central.append(central[-1]*Q(2*i-1,2*i))
        root = [Q(1)]
        for j in range(1,l+1):
            root.append(root[-1]*Q(2*j-3,2*j))
        dsum = sum(root)
        assert dsum==central[l]
        p = []
        for i in range(stop+1):
            k = i//2
            block = sum(central[k-j] for j in range(3*l,min(4*l,k+1)))/Q(l)
            val = block if i%2 else (1-dsum)*block+sum(v*central[k-j] for j,v in enumerate(root) if j<=k)
            p.append(val)
        assert p[0]==1 and not any(p[1:2*l+2]) and min(p)>=0
        assert all(x*x*(i+1)<=400 and x*x*l<=9 for i,x in enumerate(p) if i)
        a = [sum(p[j]*p[s-j] for j in range(s+1)) for s in range(stop+1)]
        assert max(a)<=2 and all(v==2 for v in a[16*l:])
        print('power series l',l,'integer sums checked',len(a),'first constant tail in sample',
              1+max(i for i,v in enumerate(a) if v!=2))


if __name__=='__main__':
    certificates()
    gates()
    transport()
    diffuse_profiles()
