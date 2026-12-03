"""Check original (unconditioned) Farkas rows and the independent positive controls."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import subprocess
from verify_branches import verify_branches
from verify_mod25 import verify_mod25

def flat():
    data=json.loads(Path('cubic_9_24.json').read_text())
    total=Counter(); lines=[]; count=0; triples=set()
    for n in range(1,25):
        row=data.get(str(n),[])
        assert len({c for c,w in row})==len(row)
        lines.append(f'{n} {len(row)}')
        for c,w in row:
            assert 0<=c<1<<n and c.bit_count()<=3 and type(w) is int and w
            total[c]+=w;count+=1
            if c.bit_count()==3: triples.add(c)
            lines.append(f'{c} {w}')
    constant=total.pop(0)
    assert constant==-121705144071 and not any(total.values())
    print('flat Farkas: terms',count,'cubic coordinates',len(triples),'constant',constant,flush=True)
    with TemporaryDirectory(dir='.') as tmp:
        binary=str(Path(tmp).resolve()/'check')
        env=dict(os.environ,TMPDIR=str(Path(tmp).resolve()))
        subprocess.run(['c++','-O3','-std=c++17','check_cube.cpp','-o',binary],check=True,env=env)
        subprocess.run([binary],input='\n'.join(lines)+'\n',text=True,check=True)
    return triples

def small_profiles():
    profiles=json.loads(Path('../06/profile_8.json').read_text())
    for m,data in [(8,profiles),(9,[[10000,[100],[41,19,11,5,24]]])]:
        want=F(0)
        for w,_,a in data:
            p=[None,F(a[0],100),F(1,2),F(a[0]+2*a[1],200),F(3,8)]
            want+=F(w,10000)*(p[1]+p[3]-p[1]*p[2]-2*p[1]*p[3]-p[1]*p[4]-p[2]*p[3]+p[2]*p[4]-p[3]*p[4])
        assert want<0
        print('four-coordinate inequality: M',m,'expectation',want)
    scores=[]
    for bits in range(16):
        a,b,c,d=[bits>>i&1 for i in range(4)]
        if a*b*c==0 and a*c*d==0:
            scores.append(a+c-a*b-2*a*c-a*d-b*c+b*d-c*d)
    assert len(scores)==13 and min(scores)==0

def controls():
    # Integral cyclic control. Multiplication and the folding step are tested directly.
    pts=[0,1,2,4]
    counts=[sum((a+b)%7==s for a in pts for b in pts) for s in range(7)]
    assert min(counts)>=1 and max(counts)==3
    print('cyclic modulus 7 ordered counts:',counts)
    # Independent numerical audit of the cubic interval estimate on every rooted set in a small prefix.
    # For a deterministic law take its actual K, which can vary with the set.
    for mask in range(256):
        pts={0}|{i for i in range(1,9) if mask>>(i-1)&1}
        r=Counter(a+b for a in pts for b in pts)
        K=max(r.values())
        for l in range(9):
            for u in range(l,9):
                h=len(pts.intersection(range(l,u+1)))
                assert 2*h**3 <= 3*K*(2*(u-l)+1)*h
                if 2*l>=u: assert h**3<=K*(2*(u-l)+1)*h
    print('cubic interval check: 11520 integral set/interval pairs')
    t=F(3,4); count=0
    for mask in range(256):
        pts={0}|{i for i in range(1,9) if mask>>(i-1)&1}
        r=Counter(a+b for a in pts for b in pts)
        if max(r.values())>3: continue
        parity=sum((-t)**i for i in pts)**2
        diagonal=sum(t**(2*i) for i in pts)
        triples=sum(t**(2*u) for u in range(1,9) for a in range(u)
                    if {a,u,2*u-a}<=pts)
        base=sum((-t)**s for s in range(17))
        holes=sum((-t)**s for s in range(17) if not r[s])
        assert parity+diagonal==2*(base+triples-holes)
        count+=1
    tail_factor=3*F(2,3)**32*(33/(1-F(2,3))+F(2,3)/(1-F(2,3))**2)
    assert tail_factor<F(1,100)
    print('finite alternating identity at 3/4:',count,'rooted sets; Abel tail factor < 1/100')

if __name__=='__main__':
    verify_branches()
    triples=flat()
    small_profiles()
    controls()
    verify_mod25()
