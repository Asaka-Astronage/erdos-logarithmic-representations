from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import csv
from scar_homometry import signature,classes


def rev(s):return tuple(s[-1]-v for v in reversed(s))
def key(x,y):return tuple(sorted((tuple(x),tuple(y))))


def exceptional(k):
    t=(k-1)//2
    a=(0,t,k)
    b=tuple(i for i in range(2*k) if int(i<k)-int(t<=i<t+k)+int(k<=i<2*k))
    return {key(u,v) for u in (a,rev(a)) for v in (b,rev(b))}


def verify():
    nc=0
    for n in range(4,71):
        found=classes(n,1)
        if n%6==3:
            t=(n-3)//6
            want={(t,5*t+2),(2*t,4*t+1)}
            assert len(found)==1 and set(found[0])==want,(n,found)
        else: assert not found,(n,found)
        nc+=sum(1 for h in range(1,n-1) for d in range(1,n-1) if d!=h)
    rows=asym=0
    root=Path('../20261130-2228_scout_et/figures/census')
    for m in range(3,20):
        for line in csv.DictReader((root/f'defect_{m}_0_1.csv').open()):
            p,q=(tuple(map(int,line[k].split())) for k in ('P','Q'))
            rows+=1
            r=Counter(a+b for a in p for b in q)
            rflip=Counter(a+b for a in rev(p) for b in q)
            n=m*m
            assert sorted(r.values())==sorted(rflip.values())==[1]*(n-2)+[2]
            if rev(p)!=p and rev(q)!=q:
                asym+=1
                assert m==3 and key(p,q) in exceptional(m)
    print('all signed profiles lengths 4..70',nc,'only length = 3 mod 6 has one nontrivial reflected class group')
    print('square scout profiles tested',rows,'both asymmetric',asym)
    # independent enumeration with unequal factor sizes, no restriction on the defect addresses
    sets=[(0,)+tuple(j+1 for j in range(9) if mask>>j&1) for mask in range(512)]
    ns=nx=0
    for p,q in combinations_with_replacement(sets,2):
        n=p[-1]+q[-1]+1
        if len(p)*len(q)!=n:continue
        r=Counter(a+b for a in p for b in q)
        if len(r)!=n-1:continue
        ns+=1
        if rev(p)!=p and rev(q)!=q:
            lens=sorted((len(p),len(q)))
            assert lens[0]==3 and lens[1]%2==1 and key(p,q) in exceptional(lens[1]),(p,q)
            nx+=1
    print('joint factor census each diameter <=9; one-scar',ns,'both asymmetric',nx)
    for k in range(3,32,2):
        for p,q in exceptional(k):
            assert len({a+b for a in p for b in q})==3*k-1 and p[-1]+q[-1]==3*k-1
            assert rev(p)!=p and rev(q)!=q
    print('explicit exceptional rectangular shapes verified for odd k=3..31')

if __name__=='__main__':verify()
