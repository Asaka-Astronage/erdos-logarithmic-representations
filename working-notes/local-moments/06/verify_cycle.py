"""Direct integer checks in residue coordinates, without NumPy or optimization tools."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json


def read(name): return json.loads(Path(name).read_text())


def histogram(pts,m):
    counts=[0]*m
    for a in pts:
        for b in pts:
            counts[(a+b)%m]+=1
    return counts


def polynomial(mask,q):
    return sum(v for c,v in q if (mask&c)==c)


def verify_cycles():
    m=19; width=9
    for w,name in [(4,'cycle19_exchange_4'),(5,'cycle19_exchange_5'),(8,'cycle19_free_8')]:
        rows=read(name+'.json')
        shared={}; atoms=0; wrap=None
        assert len(rows)==m
        for end,row in enumerate(rows):
            mass=0; counts=Counter()
            for mask,v in row:
                assert mask&1 and 0<mask<(1<<m) and type(v)==int and v>0
                pts=[i for i in range(m) if mask>>i&1]
                r=histogram(pts,m)
                for j in range(w):
                    s=(end-j)%m
                    assert 1<=r[s]<=3
                    if s>0 and wrap is None and all(a+b!=s for a in pts for b in pts):
                        wrap=(end,pts,s,r[s])
                for e in combinations(pts,2): counts[e]+=v
                mass+=v; atoms+=1
            for e in combinations(range(m),2):
                f=Fraction(counts[e],mass)
                assert shared.setdefault(e,f)==f
        if w==4:
            assert all(f==(Fraction(27,100) if e[0]==0 else Fraction(17,250)) for e,f in shared.items())
        print('cycle 19 width',w,'all rows OK, atoms',atoms,'wrap example',wrap)
    # Add the reflected copy of every prototype row to get an ordinary Farkas certificate.
    q=read('cycle19_free_cut_9.json')
    actual=[Counter() for _ in range(m)]
    for key,terms in q.items():
        end=int(key)
        for bits,coeff in terms:
            pts=[i for i in range(m) if bits>>i&1]
            assert len(pts)<=2 and 0 not in pts and bits<(1<<m)
            actual[end][bits]+=coeff
            reflected=sum(1<<((-i)%m) for i in pts)
            actual[(width-1-end)%m][reflected]+=coeff
    total=Counter()
    for line in actual: total.update(line)
    assert total[0]<0 and all(c==0 or v==0 for c,v in total.items())
    checked=[0]*m; minima=[None]*m
    for mask in range(1,1<<m,2):
        pts=[i for i in range(m) if mask>>i&1]
        r=histogram(pts,m)
        ok=[1<=v<=3 for v in r]
        for end in range(m):
            if ok[end] and all(ok[(end-j)%m] for j in range(1,width)):
                v=polynomial(mask,actual[end].items())
                assert v>=0
                minima[end]=v if minima[end] is None else min(minima[end],v)
                checked[end]+=1
    assert min(checked)>0
    print('cycle 19 width 9: all',1<<(m-1),'rooted assignments,',sum(checked),'admissible row/atom incidences, constant',total[0])
    for m in (11,13,17,19):
        cert=read(f'cycle_cubic_cut_{m}.json')
        assert cert['modulus']==m
        terms=cert['terms']
        assert all(c.bit_count()<=3 and not c&1 and c<1<<m for c,v in terms)
        min1=None; max0=None; a0=a1=0
        for mask in range(1,1<<m,2):
            pos={i for i in range(1,m) if mask>>i&1}
            if any((i+j)%m in pos for i,j in combinations(pos,2)): continue
            pts=[0,*pos]
            r=histogram(pts,m)
            if 1<=r[1]<=3:
                v=polynomial(mask,terms); a1+=1
                min1=v if min1 is None else min(v,min1)
            if 1<=r[0]<=3:
                v=sum(polynomial(sum(1<<((i*t)%m) for i in pts),terms) for t in range(1,m)); a0+=1
                max0=v if max0 is None else max(v,max0)
        assert min1==0 and max0==-cert['margin']<0
        print('cyclic cubic cut',m,'admissible rooted Schur-free counts 0,1:',a0,a1,'min f, max orbit sum',min1,max0)
    r=histogram([0,1,2,4],7)
    assert min(r)>=1 and max(r)<=3
    print('cyclic integral positive control Z/7:',r)
