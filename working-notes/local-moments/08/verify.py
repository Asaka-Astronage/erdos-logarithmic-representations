"""Check the integer separators by independent enumeration. Standard library only."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_text())


def sums(points, mod=None):
    if mod is None:
        return Counter(a+b for a in points for b in points)
    return Counter((a+b) % mod for a in points for b in points)


def verify_pairs():
    proof = read(HERE/'pair_cut.json')
    assert (proof['K'],proof['M'],proof['N']) == (3,4,16)
    total = Counter()
    feasible_atoms = 0
    prefix_cache = {}
    rows = proof['rows']
    bad_cyclic = None
    # Enumerate sets as tuples. Evaluate each polynomial everywhere by its
    # subset sum transform, independently of the discovery feature matrix.
    for row in rows:
        s,n = row['targets']
        assert 0 < s < n <= 16 and n-s <= 2
        coeff = dict(row['terms'])
        assert len(coeff)==len(row['terms'])
        assert all(0<=mask<1<<n and mask.bit_count()<=2 for mask in coeff)
        total.update(coeff)
        val = [0]*(1<<n)
        for mask,c in coeff.items():
            val[mask] = c
        for i in range(n):
            b=1<<i
            for base in range(0,1<<n,2*b):
                for low in range(base,base+b):
                    val[low+b] += val[low]
        if n not in prefix_cache:
            prefix_cache[n] = [[0]+[i for i in range(1,n+1) if m>>(i-1)&1] for m in range(1<<n)]
        for mask,points in enumerate(prefix_cache[n]):
            count = [sum(k-i in points for i in points) for k in (s,n)]
            if all((k>=4)<=r<=3 for k,r in zip((s,n),count)):
                feasible_atoms += 1
                assert val[mask]>=0
        if bad_cyclic is None:
            for size in (1,2,3):
                for extra in combinations(range(1,17),size):
                    points = (0,*extra)
                    r=sums(points,17)
                    submask=sum(1<<(i-1) for i in extra if i<=n)
                    if all(1<=r[k]<=3 for k in (s,n)) and val[submask]<0:
                        bad_cyclic=(row['targets'],points,r[s],r[n],val[submask])
                        break
                if bad_cyclic: break
    assert all(v==0 for k,v in total.items() if k) and total[0]==-384
    assert bad_cyclic is not None
    print('pair separator: rows, terms, allowed row-atoms, constant:',
          len(rows),sum(len(r['terms']) for r in rows),feasible_atoms,total[0])
    print('integer row fails modulo 17:',bad_cyclic)
    ex=(0,2,4,5,11,12)
    r=sums(ex)
    assert all((i>=4)<=r[i]<=3 for i in range(1,16))
    print('integer positive control at 15:',ex)
    old = read(HERE.parent/'04/window_2_priced_3_4_18.json')
    shared={}
    atom_count=0
    for n in range(1,17):
        row=old['laws'][str(n)]
        den=sum(weight for _,weight in row)
        counts=Counter()
        for mask,v in row:
            assert v>0 and 0<=mask<1<<n
            points=[i for i in range(1,n+1) if mask>>(i-1)&1]
            counts.update({(i,):v for i in points})
            counts.update({c:v for c in combinations(points,2)})
            rr=sums([0,*points])
            assert all((s>=4)<=rr[s]<=3 for s in range(max(1,n-1),n+1))
        atom_count+=len(row)
        for d in (1,2):
            for c in combinations(range(1,n+1),d):
                z=Fraction(counts[c],den)
                assert shared.setdefault(c,z)==z
    print('adjacent pairs positive control at 16: atoms, shared monomials:',atom_count,len(shared))


def verify_cyclic_pairs():
    # Multiplication by (t-s)^(-1) makes a pair consecutive. The row
    # pulled back has invariant prescribed first and second moments.
    source = read(HERE.parent/'04/cyclic17.json')
    checked = 0
    atoms = 0
    for s,t in combinations(range(17),2):
        gap=t-s
        row=source[str(t*pow(gap,-1,17)%17)]
        counts=Counter()
        den=sum(v for _,v in row)
        for mask,v in row:
            points=sorted(i*gap%17 for i in range(17) if mask>>i&1)
            assert 0 in points and v>0
            rr=sums(points,17)
            assert all(1<=rr[a]<=3 for a in (s,t))
            for d in (1,2):
                counts.update({c:v for c in combinations(points[1:],d)})
        for i in range(1,17):
            assert 10*counts[i,]==3*den
        for c in combinations(range(1,17),2):
            assert 200*counts[c]==17*den
        checked+=1
        atoms+=len(row)
    print('mod 17: arbitrary target pairs, positive row-atoms:',checked,atoms)


def schur_free_mod25():
    # One bit for each of the 2^24 subsets. Remove whole forbidden truth
    # table columns in bulk. No recursive extension or orbit reduction.
    n=24
    size=1<<n
    universe=(1<<size)-1
    cols=[]
    for i in range(n):
        half=1<<i
        if half < 8:
            byte = sum(1<<j for j in range(8) if (j//half)%2)
            pattern = bytes([byte])
        else:
            pattern = bytes(half//8) + bytes([255])*(half//8)
        cols.append(int.from_bytes(pattern*(size//(8*len(pattern))),'little'))
    allowed=universe
    for a,b in combinations(range(1,25),2):
        c=(a+b)%25
        if c:
            allowed &= ~(cols[a-1]&cols[b-1]&cols[c-1])
    for pos,x in enumerate(allowed.to_bytes(size//8,'little')):
        while x:
            bit=x & -x
            yield 8*pos+bit.bit_length()-1
            x ^= bit


def verify_cycle():
    proof=read(HERE/'mod25_cut.json')
    assert (proof['mod'],proof['target'])==(25,1)
    f=dict(proof['terms'])
    assert len(f)==len(proof['terms']) and all(mask%2==0 and 0<=mask<1<<25 and mask.bit_count()<=3 for mask in f)
    units=[u for u in range(1,25) if gcd(u,25)==1]
    orbit_f=Counter()
    for mon,v in f.items():
        points=[a for a in range(1,25) if mon>>a&1]
        for g in units:
            orbit_f[sum(1<<(a*g%25) for a in points)] += v
    def value(p,sites):
        return p.get(0,0)+sum(p.get(sum(1<<a for a in tup),0)
                              for k in (1,2,3) for tup in combinations(sites,k))
    nfree=nzero=none=0
    first_min=zero_max=None
    for a in schur_free_mod25():
        sites=[j for j in range(1,25) if a>>(j-1)&1]
        nfree+=1
        counts=sums([0,*sites],25)
        if 1<=counts[1]<=3:
            none+=1
            v=value(f,sites)
            first_min=v if first_min is None else min(v,first_min)
        if 1<=counts[0]<=3:
            nzero+=1
            v=value(orbit_f,sites)
            zero_max=v if zero_max is None else max(v,zero_max)
    assert 20*first_min==proof['first_min']==-100 and zero_max==proof['zero_max']==-984
    # f(g^-1 A)-min(f) and max(sum f)-sum f have this constant after cancellation.
    print('mod 25: all rooted sets, Schur-free, rows 0 and 1:',1<<24,nfree,nzero,none)
    print('mod 25: min f, max sum f, total constant:',first_min,zero_max,zero_max-20*first_min)
    # Expand the compact Farkas construction and audit coefficient cancellation.
    L=20*sum(map(abs,f.values()))+984
    rows=[Counter() for _ in range(25)]
    rows[0].subtract(orbit_f)
    rows[0][0]+=zero_max
    for u in units:
        for mon,v in f.items():
            sites=[i for i in range(1,25) if mon>>i&1]
            rows[u][sum(1<<(i*u%25) for i in sites)]+=v
        rows[u][0]-=first_min
    for a,b in combinations(range(1,25),2):
        target=(a+b)%25
        if not target: continue
        mon=(1<<a)|(1<<b)|(1<<target)
        for owner in [0,*units]: rows[owner][mon]+=L
        rows[target][mon]-=21*L
    total=Counter()
    for row in rows: total.update(row)
    assert total[0]==-884 and all(v==0 for mon,v in total.items() if mon)
    print('mod 25: expanded integer rows, penalty, constant:',len(rows),L,total[0])
    rr=sums((0,1,2,4),7)
    assert all(1<=rr[s]<=3 for s in range(7))
    print('mod 7 cubic positive control:',[rr[s] for s in range(7)])


if __name__=='__main__':
    verify_pairs()
    verify_cyclic_pairs()
    verify_cycle()
    from verify_construction import verify
    verify()
