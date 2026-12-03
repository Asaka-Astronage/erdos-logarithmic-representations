"""Integer model for the five first-window demands. No sums are taken modulo L."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product

# Coordinates are the cut, left dense band, two anchors, master row, auxiliary rows.
def unit(i):
    return tuple(int(j == i) for j in range(6))

def add(x, y):
    return tuple(a+b for a, b in zip(x,y))

def sub(x, y):
    return tuple(a-b for a, b in zip(x,y))

ONE, P, A, B, F, G = map(unit, range(6))
TWO = add(ONE,ONE)
SHIFT = sub(F,TWO)
core = {'P':P, 'A':A, 'B':B}
HIGH = dict(core)
HIGH.update({c+'s':add(z,SHIFT) for c,z in core.items()})
HIGH.update({'FA':sub(F,A), 'FB':sub(F,B), 'GA':sub(G,A), 'GB':sub(G,B),
             'GT':sub(G,ONE)})
LOW = {'M':sub(TWO,P), 'T':ONE}
ALL = HIGH | LOW
COORD = (100000,104321,114732,123193,345821,372463)

def groups():
    out = defaultdict(list)
    for i,j in combinations_with_replacement(ALL,2):
        out[add(ALL[i],ALL[j])].append((i,j))
    return out

def dot(x):
    return sum(a*b for a,b in zip(x,COORD))

def geometry():
    grouped = groups()
    values = sorted(dot(x) for x in grouped)
    assert len(values)==len(set(values))
    print('distinct formal sums:',len(values),'minimum center separation:',min(b-a for a,b in zip(values,values[1:])), '/ 100000')
    print('coincidences involving low points:')
    for items in grouped.values():
        if len(items)>1 and any(x in LOW or y in LOW for x,y in items):
            print(items)

def band(d):
    return range((d+1)//2,d)

def layout(ds,p=19):
    # The small sample can use a larger gap, leaving the exact integer proof unchanged.
    H=max(ds)
    triples=[us for js in combinations(range(5),3) for us in product(*(band(ds[j]) for j in js))]
    assert all(u+w>2*v for u,v,w in triples)
    assert len(set(triples))==len(triples)
    assert len({a+b for a,b in combinations_with_replacement(ds,2)})==15
    m=len(triples)
    # The quadratic digit makes pair sums unique including repetition.
    tags=[(4*H+1)*(i+2*m*i*i) for i in range(m)]
    rad=tags[-1]+2*H+1
    # In the finite model choose Q to exceed every ordinary sum of tag shifts.
    q=2*H+1
    step=q*((8*rad+q)//q)
    span=step*(2*p*p+p)
    scale=100000*q*(10*(span+rad)+1)
    c, a, b, f, center=(v*(scale//100000) for v in COORD[1:])
    dense=[c+step*(2*p*i+(i*i)%p) for i in range(p)]
    base=dense+[a,b]
    ys={y+s for y in base for s in [0]+[f-2*scale+d for d in ds]}
    ys.update([f-a,f-b])
    rows={f}
    for tag,us in zip(tags,triples):
        n=center+tag
        ys.update((n-a,n-b))
        ys.update(n-scale+u for u in us)
        rows.add(n)
    return scale, sorted(ys), base, rows, triples

def sums(points):
    return Counter(a+b for a,b in combinations(sorted(set(points)),2))

def choices(ds,requested):
    # Enumerate at most two mixed demands, then choose one strict low pair per other demand.
    k=len(requested)
    for mixed in combinations(requested,min(2,k)):
        others=sorted(set(requested)-set(mixed))
        if len(others)>2:
            continue
        menus=[[(u,ds[j]-u) for u in range(1,(ds[j]+1)//2)] for j in others]
        # Test pairs closest to the midpoint first.
        for pairs in product(*(list(reversed(opts)) for opts in menus)):
            yield mixed,pairs

def small():
    ds=(1,2,5,15,55)
    L,ys,base,rows,triples=layout(ds)
    ysset=set(ys)
    high=sums(ys)
    profile=Counter(high.values())
    assert sum(profile[k]*k for k in profile)==len(ys)*(len(ys)-1)//2
    assert max(high.values())==2
    assert all(high[n]==2 for n in rows)
    assert all(L<=y<4*L for y in ys)
    assert set(y for y in ys if y<2*L)==set(base)
    print('model L, high points, left band, triples:',L,len(ys),len(base),len(triples))
    print('all high pair histogram:', sorted(profile.items()), 'tested double rows:',len(rows))
    print('stable first-scale cut interval length at least', L//50)
    ordered_rows=sorted(rows)
    for n in rows:
        assert n<4*L and n>=2*(L+L//50)
        assert all(L+L//50<=y<4*L for y in (base[-2],base[-1],n-base[-2],n-base[-1]))
    passed=0
    for size in range(5):
        for req in combinations(range(5),size):
            for mixed,pairs in choices(ds,req):
                low={2*L-ds[j]-base[0] for j in mixed}
                low.update(L-v for pair in pairs for v in pair)
                extra=sums(low)
                extra.update(x+y for x in low for y in ys)
                if any(high[t]+v>4 for t,v in extra.items()):
                    continue
                assert all(high[2*L-ds[j]]+extra[2*L-ds[j]]>=1 for j in req)
                passed+=1
                break
            else:
                raise AssertionError(req)
    print('proper subfamilies with global upper four:',passed,'/ 31')
    # Full set. Enumerate witnesses in low deficits at the three forced low-low demands.
    index={u:i for i,u in enumerate(triples)}
    tested=0
    for js in combinations(range(5),3):
        menus=[[(v,ds[j]-v) for v in range(1,ds[j]//2+1)] for j in js]
        for pairs in product(*menus):
            u=tuple(max(pair) for pair in pairs)
            assert u in index
            n=ordered_rows[1+index[u]]  # master precedes the auxiliary band
            pts={L-v for pair in pairs for v in pair}
            assert high[n]==2
            assert sum(n-x in ysset for x in pts)>=3
            tested+=1
    print('three low-low choices checked, diagonals included:',tested)
    for y in base:
        assert all(y+min(rows)-(2*L-d) in ys for d in ds)
    print('checked mixed lifts:',5*len(base))
    print('linear family; witnesses in the dense core for one shifted copy:',len(base[:-2])*(len(base[:-2])-1)//2)
if __name__=='__main__':
    geometry()
    small()
