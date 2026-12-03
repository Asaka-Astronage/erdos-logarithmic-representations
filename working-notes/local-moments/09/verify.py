"""Independent integer and rational checks. No LP or discovery imports."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, lcm
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def read(name):
    return json.loads((HERE / name).read_text())


def points(mask, m):
    return [i for i in range(m) if mask & (1 << i)]


def transport(mask, u, m):
    return sum(1 << (u*i % m) for i in points(mask, m))


def all_sums(atoms, m):
    return Counter((a+b) % m for a in atoms for b in atoms)


def masks_up_to_two(m):
    return [sum(1 << i for i in pair)
            for size in (1, 2) for pair in combinations(range(1, m), size)]


def check_rows(m, laws):
    assert set(laws) == set(range(m))
    cs = masks_up_to_two(m)
    base = None
    for s, law in sorted(laws.items()):
        weight = sum(w for a, w in law)
        moments = [0]*len(cs)
        for mask, w in law:
            assert 0 < mask < (1 << m) and mask & 1 and w > 0
            r = all_sums(points(mask, m), m)
            assert 1 <= r[s] <= 2
            for i, c in enumerate(cs):
                if mask & c == c:
                    moments[i] += w
        if base is None:
            base = weight, moments
        old, previous = base
        assert all(a*old == b*weight for a, b in zip(moments, previous))
    return sum(map(len, laws.values())), len(cs)*m


def check_positive(m):
    if m == 21:
        reps = {int(s): a for s, a in read('small_21.json')['laws'].items()}
    else:
        law = read(f'cycle_{m}.json')['law']
        reps = {0: law, 1: law}
    units = [u for u in range(1,m) if gcd(u,m)==1]
    laws = {}
    for s in range(m):
        rep, u = next((r,u) for r in reps for u in units if r*u%m == s)
        laws[s] = [(transport(a,u,m),w) for a,w in reps[rep]]
    n, k = check_rows(m,laws)
    print(f'cyclic m={m}: feasible, {n} weighted atoms, {k} moment checks')
    if m == 17:
        first, *rest = laws[1]
        modified = {**laws, 1:[(first[0],first[1]+1),*rest]}
        try:
            check_rows(m, modified)
        except AssertionError:
            print('perturbed atom weight rejected')
        else:
            raise AssertionError('corruption went undetected')


def forbidden(m):
    bad = set()
    # Derive forced zero pairs from actual ordered sums in the three-point set.
    for a,b in combinations(range(1,m),2):
        if max(all_sums([0,a,b],m).values()) > 2:
            bad.add((1<<a)|(1<<b))
    return bad


def minimums(m, reps, bad):
    values = {s:[] for s in reps}
    for mask in range(1,1<<m,2):
        if any(mask & c == c for c in bad):
            continue
        r = all_sums(points(mask,m),m)
        for s,row in reps.items():
            if 1 <= r[s] <= 2:
                values[s].append(sum(w for c,w in row if mask & c == c))
    return values


def flatten_and_price(m, reps, units, bad):
    """Restore forbidden atoms and price the actual integer polynomials on all rows."""
    flat = [Counter() for _ in range(m)]
    for s,row in reps.items():
        for u in units:
            for bits,w in row:
                flat[s*u%m][transport(bits,u,m)] += w
    penalty = 1 + max(sum(abs(w) for w in row.values()) for row in flat)
    for bits in bad:
        a,b = points(bits,m)
        counts = all_sums([0,a,b],m)
        donor = next(s for s in range(m) if counts[s]>2)
        for row in flat:
            row[bits] += penalty
        flat[donor][bits] -= m*penalty
    total = Counter()
    for row in flat:
        total.update(row)
    assert total[0]<0 and all(w==0 for bits,w in total.items() if bits)
    # Evaluate every polynomial on the whole Boolean cube by subset summation.
    allowed = [[] for _ in range(m)]
    for mask in range(1,1<<m,2):
        counts = all_sums(points(mask,m),m)
        for s in range(m):
            if 1 <= counts[s] <= 2:
                allowed[s].append(mask>>1)
    for row,indices in zip(flat,allowed):
        values = [0]*(1<<(m-1))
        for c,w in row.items():
            assert not c&1
            values[c>>1] += w
        for i in range(m-1):
            step=1<<i
            for start in range(step,len(values),2*step):
                for k in range(start,start+step):
                    values[k] += values[k-step]
        assert min(values[k] for k in indices)>=0
    return sum(map(len,allowed))


def check_negative(m):
    units = [g for g in range(1,m) if gcd(g,m)==1]
    bad = forbidden(m)
    # A two-diagonal collision alone is allowed also for even m.
    expected = {sum(1<<x for x in {a,b}) for a in range(1,m)
                for b in (-a%m,2*a%m) if b and b!=a}
    assert bad == expected
    if m == 11:
        old = read('../02/cyclic_11_2_all.json')
        rows = {int(s):[(sum(1<<i for i in c),w) for c,w in row]
                for s,row in old['dual'].items()}
        bad = set()
    elif m == 13:
        data = read('cycle_13.json')
        terms = Counter()
        for c,b,w in data['cut']:
            assert any(transport(c,g,m)==b for g in units)
            terms[c]+=w
            terms[b]-=w
        # min(f)=2, so f-2 is nonnegative and has negative average constant.
        terms[0]-=data['min']
        rows = {1:list(terms.items())}
    else:
        rows = {int(s):row for s,row in read(f'small_{m}.json')['rows'].items()}
    vals = minimums(m,rows,bad)
    assert all(v and min(v)>=0 for v in vals.values())
    # Check coefficients after actually expanding all unit images.
    total = Counter()
    for row in rows.values():
        for c,w in row:
            for g in units:
                total[transport(c,g,m)]+=w
    assert all(v==0 for c,v in total.items() if c)
    assert total[0]<0
    actual = flatten_and_price(m,rows,units,bad)
    print(f'cyclic m={m}: infeasible, {actual} original row/atom pairs, expanded constant {total[0]}')


def even_identity():
    tests=0
    for m in range(2,13,2):
        h=m//2
        for mask in range(1,1<<m,2):
            A=points(mask,m)
            r=all_sums(A,m)
            U=Counter((i+j)%m for pos,i in enumerate(A) for j in A[pos:])
            ps=sum((-1)**i for i in A)
            diff=sum(((i in A)-((i+h) in A))**2 for i in range(h))
            pair=sum(i in A and i+h in A for i in range(h))
            assert ps**2+diff==2*(sum((-1)**s*U[s] for s in range(m))-pair)
            for s in range(m):
                if 1<=r[s]<=2:
                    assert U[s] == 1+int(s%2==0 and s//2 in A and s//2+h in A)
            tests+=1
    print('even character and local diagonal identities on',tests,'rooted sets')


def odd_masks():
    tests=0
    for m in range(37,130,2):
        # Inspect actual completed representations and enumerate candidate pairs by sum.
        F_edges = {(i,j) for i,j in combinations(range(1,m),2)
                   if max(all_sums([0,i,j],m).values())>2}
        repaired={}
        D=(m-3)//2
        for s in range(1,m):
            edges=[(i,j) for i in range(1,m) if i<(j:=(s-i)%m) and j!=0]
            k=sum(e in F_edges for e in edges)
            assert k==sum(3*i%m==s for i in range(m)) and len(edges)==D
            if k:
                h=(s*pow(2,-1,m))%m
                options=[tuple(sorted(((h-a)%m,(h+a)%m))) for a in (1,2,3)]
                e=next(e for e in options if e in edges and e not in F_edges)
                repaired[e]=k
            else:
                e=None
            assert sum(1+(k if edge==e else 0) for edge in edges if edge not in F_edges)==D
            tests+=1
        deg=Counter(i for edge in repaired for i in edge)
        forbid_degree=Counter(i for edge in F_edges for i in edge)
        assert max(deg.values())<=6 and max(forbid_degree.values())<=3
        if m in (39,41):
            # For every pair enumerate states of all shared AND-conditions.
            # A private condition contributes its pass probability independently.
            # Count assignments of the intersection of the two bit lists directly.
            conditions={i:{} for i in range(1,m)}
            for i,j in F_edges:
                conditions[i][('F',i,j)]=0
                conditions[j][('F',i,j)]=1
            for (i,j),k in repaired.items():
                for b in range((k+1).bit_length()-1):
                    for v in (i,j):
                        conditions[v][('R',i,j,b)]=1
            for i,j in combinations(range(1,m),2):
                lhs,rhs=conditions[i],conditions[j]
                common=sorted(lhs.keys()&rhs.keys())
                ok=sum(all(a==lhs[c]==rhs[c] for a,c in zip(bits,common))
                       for bits in product(range(2),repeat=len(common)))
                alpha_i,alpha_j=F(1,2**len(lhs)),F(1,2**len(rhs))
                joint=F(ok,2**len(lhs.keys()|rhs.keys()))
                factor=0 if (i,j) in F_edges else 1+repaired.get((i,j),0)
                assert joint == alpha_i*alpha_j*factor and min(alpha_i,alpha_j)>=F(1,2**15)
    print('odd construction: forced and repaired pair counts checked for',tests,'nonzero targets; exact mask laws at m=39,41')


def bohr_geometry():
    # Use an integer grid for all centers and endpoints. For each midpoint interval
    # directly inspect the pair-sum intervals rather than relying on ternary digits.
    den=lcm(12,4*729,2*6144)
    centers=[5*(den//12)+sum(d*3**i for i,d in enumerate(digits))*(den//(4*729))
             for digits in product(range(2),repeat=6)]
    rad=den//(2*6144)
    assert all(5*(c-rad)>2*den and 5*(c+rad)<3*den for c in centers)
    assert all(3*(c-rad)>den and 3*(c+rad)<2*den for c in centers)
    count=0
    for c in centers:
        for a in centers:
            for b in centers:
                dist=(a+b-2*c)%den
                hit=min(dist,den-dist)<=4*rad
                assert hit==(a==b==c)
                count+=1
    d=F(2*rad*len(centers),den)
    delta=F(2*rad,den)
    # In each cell, intersection length is linear on each side of the center.
    area=len(centers)*F(2*rad*rad,den**2)
    assert area/d**3==F(3,4) and d==F(1,96)
    assert 8/(3*d*d)*(8+delta/2)/2**21<F(1,4)
    for s,j in product(range(4),repeat=2):
        patterns=[{k,(k+1)%4} for k in range(4)]
        counts=[sum((s-a)%4 in R for a in R) for R in patterns]
        assert sum(counts)==4 and sum(n for n,R in zip(counts,patterns) if j in R)==2
    # Check the phase separation as ordinary rational endpoints.
    lo,hi=F(2,5),F(3,5)
    assert 2*hi-1==3*lo-1<3*hi-1==2*lo
    assert 2*hi-1<F(2,5)<F(3,5)<2*lo
    assert F(1,2592)-F(1,16384)>F(1,4096)
    print('circle model:',count,'center triples, all 16 residue identities, midpoint integral/density^3 =',area/d**3)


def integer_controls():
    samples=[]
    for tail in range(1<<16):
        A=[0]+[i+1 for i in range(16) if tail & (1<<i)]
        r=Counter(a+b for a in A for b in A)
        if max(r[s] for s in range(1,17))<=3 and all(r[s] for s in range(6,17)):
            samples.append((set(A),r))
    assert len(samples)>1
    for s in range(7,17,2):
        for j in range(s+1):
            assert sum((j in A)*sum(a<s-a and s-a in A for a in A) for A,_ in samples)==sum(j in A for A,_ in samples)
    # Square (2) to use only integers for the square-root constant.
    L=8
    checks=0
    for q in (2,3,4):
        for r in range(q):
            for B in range(1<<q):
                if not all(B&(1<<a) or B&(1<<((r-a)%q)) for a in range(q)):
                    continue
                for j in range(L+1):
                    H=sum(s%q==r for s in range(max(6,j),L+1))
                    ones=sum(j in A for A,_ in samples)
                    mass=sum((j in A)*sum(bool(B&(1<<(a%q))) for a in A if a<=L) for A,_ in samples)
                    assert (6*mass*len(samples))**2*(3*(2*L+1))**3 >= (ones*H)**4
                    checks+=1
    print('integer positive control:',len(samples),'true prefixes; fixed-coordinate identities and',checks,'finite residue bounds')
    # A positive two-point cyclic law can lose integer coverage at a folded sum.
    witness=None
    for a,w in read('cycle_17.json')['law']:
        A=points(a,17)
        for g in range(1,17):
            B=points(transport(a,g,17),17)
            if not any(i+j==g for i in B for j in B):
                witness=(g,B,all_sums(B,17)[g]);break
        if witness:
            break
    assert witness
    print('positive-weight folded atom (target, set, modular r):',witness)


if __name__=='__main__':
    check_rows(2,{j:[(3,1)] for j in range(2)})
    check_rows(3,{j:[(3,1)] for j in range(3)})
    for m in range(4,17):
        check_negative(m)
    for m in (17,19,21,23):
        check_positive(m)
    even_identity()
    odd_masks()
    bohr_geometry()
    integer_controls()
    from verify_phase import check, check_one, price_quadratic
    check()
    check_one()
    for mode in ('all','anchor','end'):
        price_quadratic(f'phase_pairs_{mode}.json')
    print('PASS')
