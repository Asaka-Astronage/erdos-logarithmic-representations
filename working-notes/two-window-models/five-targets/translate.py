"""Check all specified rows in a complete two-translate instance, using integer endpoints."""
from itertools import combinations, combinations_with_replacement, product
from random import Random
from model import COORD, sums


def build(ds, last, p):
    h=max(ds)
    periods=range(last+1)
    bands=[range((d-last+1)//2,d) for d in ds]
    triples=[v for ids in combinations(range(len(ds)),3) for v in product(*(bands[j] for j in ids))]
    assert all(x+z>2*y and x<y<z for x,y,z in triples)
    assert len({s+t for s,t in combinations_with_replacement(ds,2)})==len(ds)*(len(ds)+1)//2
    m=len(triples)
    tags=[(4*h+1)*(i+2*m*i*i) for i in range(m)]
    q=2*h+1
    D=2*(last+1)
    mult=q*(100*(tags[-1]+3*h+1)//q+1)
    marks=[mult*(i+4*(D+1)*i*i) for i in range(1,D+1)]
    step=q*(10*(marks[-1]+tags[-1]+3*h+1)//q+1)
    L=100000*q*(100*(step*(2*p*p+1)+1))
    c,a,b,f,z=[v*(L//100000) for v in COORD[1:]]
    C=[c+step*(2*p*i+i*i%p) for i in range(p)]
    anchors=[(a+marks[2*t],b+marks[2*t+1]) for t in periods]
    B=C+[v for pair in anchors for v in pair]
    core={y+w for y in B for w in [0]+[f-2*L+d for d in ds]}
    for t,(at,bt) in enumerate(anchors):
        core.update([f+t-at,f+t-bt])
    blocks=[]
    for tag,vs in zip(tags,triples):
        n=z+tag
        block=[n-anchors[0][0],n-anchors[0][1]]+[n-L+u for u in vs]
        blocks.append((n,vs,block))
    return L,C,B,core,f,blocks


def reps(n, ys, small):
    return sum(2*y<n and n-y in ys for y in small)


def test(ds, complete):
    last=1
    L,C,B,core,f,blocks=build(ds,last,23)
    ys=core.union(*(row[2] for row in blocks))
    assert set(y for y in ys if y<2*L)==set(B)
    # At these n the smaller endpoint is <2L, since n<4L.
    rownums={f+t for t in range(last+1)} | {row[0] for row in blocks}
    assert all(reps(n,ys,B)==2 for n in rownums)
    for n,vs,block in blocks:
        assert all(n-L+u in ys for u in vs)
    for t in range(last+1):
        for d in ds:
            s=2*L-d+t
            assert all(f+t-s+y in ys for y in B)
    rng=Random(912)
    sample=blocks if complete else rng.sample(blocks,120)
    sub=core.union(*(row[2] for row in sample))
    maxsub=max(sums(sub).values())
    assert maxsub==2
    anchors=rng.sample(C,len(ds)*(last+1))
    demands=[2*L-d+t for t in range(last+1) for d in ds]
    X={s-y for s,y in zip(demands,anchors)}
    extra=sums(X)
    extra.update(x+y for x in X for y in ys)
    assert all(extra[s]==1 for s in demands)
    first=max(v for n,v in extra.items() if L<=n<2*L)
    assert first<=2
    # Scan every value receiving three or more new pairs. Others are safe by the proved high cap.
    big={n:v for n,v in extra.items() if v>=3}
    assert big=={f+t:len(ds) for t in range(last+1)}
    print('translated model',ds,'L',L,'Y',len(ys),'left',len(B),'triples',len(blocks),
          'verified double rows',len(rownums),'direct all-pair subset',len(sub),'peak',maxsub)
    print('full model, low points',len(X),'specified targets',len(demands),
          'first peak',first,'extra >=3:',[(n-f,v) for n,v in sorted(big.items())],
          'total at masters:',[v+reps(n,ys,B) for n,v in sorted(big.items())])


if __name__=='__main__':
    test((2,4,12,44),True)
    test((2,4,12,44,172),False)
