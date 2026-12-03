"""Independent certificate replay. Only the Python standard library is needed."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations,product
from math import gcd
from pathlib import Path
import json

def read(name):
    return json.loads(Path(name).read_text())

def features(N,pairs=True):
    vertices=range(1,N+1)
    return [(i,) for i in vertices]+(list(combinations(vertices,2)) if pairs else [])

def subset(mask,n):
    assert isinstance(mask,int) and 0<=mask<2**n
    return {0}|{i for i in range(1,n+1) if mask & (1<<(i-1))}

def count(A,n,m=0):
    return sum(((n-a)%m if m else n-a) in A for a in A)

@lru_cache(None)
def good(n,K,M):
    return [mask for mask in range(2**n) if int(n>=M)<=count(subset(mask,n),n)<=K]

def moments(law,n,cs,valid):
    total=sum(v for _,v in law); assert total>0
    numer=Counter()
    for mask,v in law:
        A=subset(mask,n)
        assert type(v)==int and v>0 and valid(A)
        numer.update({c:v for c in cs if all(i in A for i in c)})
    return {c:Fraction(numer[c],total) for c in cs}

def laws(w,T,C,K,M,inc=None):
    assert set(map(int,w))==set(T)
    common={}
    for n in T:
        local=moments(w[str(n)],n,[c for c in C if c[-1]<=n and (inc is None or (n,c) in inc)],lambda A:int(n>=M)<=count(A,n)<=K)
        for c,v in local.items(): assert common.setdefault(c,v)==v,(n,c,v)

def poly(row,n):
    out=Counter()
    for c,v in row:
        assert isinstance(v,int) and list(sorted(set(c)))==c and len(c)<=2 and all(1<=i<=n for i in c)
        out[tuple(c)]+=v
    return out

def minimum(row,words,n):
    # Zeta transform: accumulate an individual coefficient into all its supersets.
    values=[0]*(1<<n)
    for c,a in row.items(): values[sum(1<<(i-1) for i in c)]+=a
    for i in range(n):
        step=1<<i
        for base in range(0,len(values),2*step):
            for j in range(base,base+step): values[j+step]+=values[j]
    return min(values[k] for k in words)

def dual(q,T,C,K,M):
    total=Counter()
    assert set(map(int,q))<=set(T)
    for key,row in q.items():
        n=int(key); p=poly(row,n)
        assert set(p)-{()}<=set(C)
        assert minimum(p,good(n,K,M),n)>=0
        total.update(p)
    assert total[()]<0 and all(not v for c,v in total.items() if c)
    return total[()]

def core(K,M):
    d=read(f'core_{K}_{M}.json');N=d['N'];T=d['targets']; C=list(map(tuple,d['moments']))
    assert min(T)>=1 and max(T)<=N
    constant=dual(d['dual'],T,C,K,M)
    tags=[]
    for w in d['deletions']:
        if 'target' in w:
            n=w['target'];tags.append(('target',n)); laws(w['laws'],[s for s in T if s!=n],C,K,M)
        else:
            c=tuple(w['moment']);tags.append(('moment',c)); laws(w['laws'],T,[v for v in C if v!=c],K,M)
    assert len(tags)==len(set(tags)) and set(tags)=={('target',n) for n in T}|{('moment',c) for c in C}
    laws(read(f'plain_{K}_{M}.json'),range(1,N+1),features(N,False),K,M)
    print('core',K,M,N,'sum',constant,'deletions',len(tags),'full singleton control OK')
    logic=read(f'logic_{K}_{M}.json')
    assert dual(logic['dual'],range(1,N+1),features(N),K,M)==-1
    proved=set()
    def holds(e,A): return all((abs(v) in A)==(v>0) for v in e)
    for n,e,prior in logic['steps']:
        assert all(tuple(v) in proved and all(abs(i)<=n for i in v) for v in prior)
        assert all(abs(i)<=n for i in e) and len(e)<=2
        for mask in good(n,K,M):
            A=subset(mask,n)
            assert not holds(e,A) or any(holds(v,A) for v in prior)
        proved.add(tuple(e))
    assert () in proved
    print('implications',K,M,len(logic['steps']))
    rows=read(f'incidences_{K}_{M}.json')
    assert T==rows['targets']
    inc={(int(n),tuple(c)) for n,row in rows['dual'].items() for c,v in row if c and v}
    constant=dual(rows['dual'],T,C,K,M)
    seen=set()
    for w in rows['deletions']:
        e=(w['n'],tuple(w['c']))
        assert e in inc and e not in seen
        seen.add(e)
        laws(w['laws'],T,C,K,M,inc-{e})
    assert seen==inc
    print('individual gluing equalities',K,M,len(inc),'dual sum',constant)

def prefix(K,M,N):
    # Maintain the coefficients of the square when adding the next exponent.
    levels=[[((0,),[1]+[0]*N)]]
    for n in range(1,N+1):
        layer=[]
        for A,r in levels[-1]:
            if int(n>=M)<=r[n]<=K: layer.append((A,r))
            if int(n>=M)<=r[n]+2<=K:
                s=r.copy()
                for a in A:
                    if a+n<=N:s[a+n]+=2
                if 2*n<=N:s[2*n]+=1
                layer.append((A+(n,),s))
        levels.append(layer)
    assert not levels[N] and levels[N-1]
    a=levels[N-1][0][0]
    rr=Counter(i+j for i,j in product(a,repeat=2))
    assert all(int(i>=M)<=rr[i]<=K for i in range(1,N))
    print('integer',K,M,'last',N-1,'last layer',len(levels[-2]),'total nodes',sum(map(len,levels)),'example',a)
    return a

def parity(path):
    sets=list(map(set,read(path))); assert len(sets)==8 and all(0 in A for A in sets)
    n=int(path.stem.split('_')[1])
    laws=[[a for j,a in enumerate(sets) if j.bit_count()%2==e] for e in range(2)]
    assert all(0<=i<=n for A in sets for i in A)
    for c in features(n):
        assert sum(all(i in A for i in c) for A in laws[0])==sum(all(i in A for i in c) for A in laws[1])
    rs=[[Counter(a+b for a,b in product(A,repeat=2)) for A in side] for side in laws]
    first=next(i for i in range(1,2*n+2) if all(any(not 1<=r[i]<=4 for r in side) for side in rs))
    assert first>n
    print('parity',n,'covered through',first-1)

def cyclic(path):
    d=read(path);m=d['m'];K=d['K'];h=set(d['holes']);U=d['units']
    assert set(U)=={u for u in range(1,m) if gcd(m,u)==1 and {a*u%m for a in h}==h}
    def rep(n):return min(u*n%m for u in U)
    targets=range(1 if d.get('skip_zero') else 0,m)
    reps=set(map(rep,targets)); fs=features(m-1)
    if 'laws' in d:
        assert set(map(int,d['laws']))==reps
        combined={}
        for n in targets:
            v=rep(n); u=next(u for u in U if u*v%m==n)
            law=[]
            for mask,amt in d['laws'][str(v)]:
                B={u*i%m for i in subset(mask,m-1)}
                law.append((sum(1<<(i-1) for i in B if i),amt))
            for c,p in moments(law,m-1,fs,lambda A:int(n not in h)<=count(A,n,m)<=K).items():
                assert combined.setdefault(c,p)==p
        print('cyclic',m,K,'holes',sorted(h),'start',targets.start,'exact feasible')
    else:
        assert set(map(int,d['dual']))==reps
        total=Counter()
        for n0,row in d['dual'].items():
            n=int(n0);p=poly(row,m-1)
            admissible=[t for t in range(1<<(m-1)) if int(n not in h)<=count(subset(t,m-1),n,m)<=K]
            assert minimum(p,admissible,m-1)>=0
            for u in U:
                for c,a in p.items():total[tuple(sorted(u*i%m for i in c))]+=a
        assert total[()]<0 and all(not v for c,v in total.items() if c)
        print('cyclic',m,K,'holes',sorted(h),'start',targets.start,'integer dual sum',total[()])

def colors(w,n,covered):
    q=2*w+3; half=n//2
    shift=next(d for d in (w+1,w+2) if n%2 or d!=half%q)
    reserved={shift}
    if n%2==0:reserved.add(half%q)
    out=[{0} for _ in range(q)]
    for j in range(1,n+1):
        if j<=half: c=j%q
        else:
            i=n-j
            patch=covered and 1<=i<=q and i%q not in reserved
            c=(i+(0 if patch else shift))%q
        out[c].add(j)
    return out

def width_checks():
    num=0
    for w in range(10):
        for n in range(1,181):
            for cover in ((False,True) if n>=6*w+7 else (False,)):
                sets=colors(w,n,cover)
                assert Counter(i for A in sets for i in A if i)==Counter(range(1,n+1))
                for A in sets:
                    a=sorted(A-{0})
                    assert all(j-i>w for i,j in zip(a,a[1:]))
                    # Count ordered pairs by direct summation, independently of the coloring.
                    assert int(cover)<=sum(x+y==n for x in A for y in A)<=2
                num+=1
    print('distance bound coloring cases',num)
    # Check the boundary actually changes the models on two explicit residues.
    for m,K,A in [(3,2,{0,1}),(7,3,{0,1,2,4}),(10,4,{0,1,2,3,6})]:
        rr=Counter((i+j)%m for i,j in product(A,repeat=2))
        assert all(1<=rr[i]<=K for i in range(m));print('cyclic point mass',m,K,sorted(A),list(rr[i] for i in range(m)))

if __name__=='__main__':
    for K,M in [(2,2),(3,1)]:core(K,M)
    for args in [(2,2,10),(3,1,13),(2,6,16),(3,3,15),(3,4,16),(4,1,56)]: prefix(*args)
    for path in sorted(Path('.').glob('priced_*.json')):
        d=read(path);K,M,N=(d[k] for k in ('K','M','N'));T=range(1,N+1);C=features(N)
        if 'dual' in d:print('priced',K,M,N,'dual sum',dual(d['dual'],T,C,K,M))
        else:laws(d['laws'],T,C,K,M);print('priced',K,M,N,'full pair feasible')
    for path in sorted(Path('.').glob('trade_*.json')):parity(path)
    for path in sorted(Path('.').glob('cyclic_*.json')):cyclic(path)
    width_checks()
    from odd_cycle import enumerate_laws
    for m in (13,15):enumerate_laws(m)
    print('ALL EXACT CHECKS PASSED')
