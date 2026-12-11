"""Independent integer enumeration and small-field audits of the proofs."""
from fractions import Fraction
from itertools import combinations
from math import comb, factorial
import json
from pathlib import Path

import numpy as np
from scipy.integrate import quad

ROOT=Path(__file__).resolve().parent


def recount(points,p):
    pts=np.array(points)
    assert len(np.unique(pts,axis=0)) == len(pts)
    k=len(pts)
    j,l=np.triu_indices(k)
    pair=pts[j]+pts[l]
    r=np.zeros(p**3,dtype=int)
    u=np.zeros_like(r)
    for i,a in enumerate(pts):
        mask=j>=i
        y=(pair[mask]+a)%p
        loc=(y[:,0]*p+y[:,1])*p+y[:,2]
        same=(j[mask]==i).astype(int)+(j[mask]==l[mask])
        np.add.at(r,loc,np.array([6,3,1])[same])
        np.add.at(u,loc[same==0],1)
    return r,u


def witness_audit():
    for fname,modes in [('field_witnesses.jsonl',['energy','two']),('rounded_witnesses.jsonl',['best'])]:
        for line in (ROOT/fname).read_text().splitlines():
            row=json.loads(line)
            p=row['p']
            for mode in modes:
                s=row[mode]
                r,u=recount(s['points'],p)
                assert len(s['points'])==3*p and r.sum()==(3*p)**3
                assert r @ r==s['energy'] and r.max()==s['peak']
                assert (r==0).sum()==s['holes']
                assert np.isin(u,[2,6]).sum()==s['two_hits']
                assert np.isin(r,[12,36]).sum()==s['actual_two_hits']
                assert np.count_nonzero(r%3)==3*p
                assert np.array_equal(np.sort(np.ravel_multi_index((3*np.array(s['points']).T)%p,(p,)*3)),np.flatnonzero(r%3))
                print(fname,p,mode,'energy',r@r,'holes',s['holes'],'12/36',s['actual_two_hits'],'peak',r.max())


def weighted_system():
    q=11
    tuples=np.indices((q,)*6,dtype=np.int8).reshape(6,-1).T
    balanced=np.all(np.sort(tuples[:,:3],axis=1)==np.sort(tuples[:,3:],axis=1),axis=1)
    assert balanced.sum()==6*q**3-9*q*q+4*q
    sig=np.array([1,1,1,-1,-1,-1])
    n=np.array([3,5,7])
    a,b,c=np.eye(3,dtype=int)
    z=np.zeros(3,dtype=int)
    offsets=[[z]*6,[a,b,a,b,a,a],[a,b,c,z,a+b,c],[a,b,-a-b,z,z,z]]
    for labels in offsets:
        w=(np.array(labels)+n)*sig[:,None]
        ok=np.ones(len(tuples),dtype=bool)
        for power in (1,2,3):
            ok &= np.all(((tuples.astype(int)**power%q)@w)%q==0,axis=1)
        assert not np.any(ok & ~balanced)
        print('exact affine character test',len(set(map(tuple,labels))),int(ok.sum()),'solutions, all diagonal')
    # Singular-matrix mass for a prescribed nonzero frequency in the q=3 test.
    small=np.indices((3,)*9,dtype=np.int8).reshape(9,-1).T.reshape(-1,3,3)
    kills=np.all((small@np.array([1,1,0]))%3==0,axis=1)
    assert kills.sum()*27==len(small)
    print('singular frequency mass',Fraction(int(kills.sum()),len(small)))


def two_level_planes():
    survivors=[]
    total=0
    for bars in combinations(range(27),6):
        edges=(-1,)+bars+(27,)
        h=tuple(edges[i+1]-edges[i]-1 for i in range(7))
        total+=1
        if sum(x*x for x in h)!=105:
            continue
        if all(sum(x*h[(i+j)%7] for i,x in enumerate(h))==56 for j in (1,2,3)):
            survivors.append(h)
    assert total==comb(27,6)==296010
    assert len(survivors)==7 and all(sorted(h)==[2]*6+[9] for h in survivors)
    assert (23*2+34*3)%7==1 and (8*21)%7==0
    print('p=7 exact two-level obstruction:', total, 'plane profiles,',len(survivors),
          'survivors, incompatible incidence residues 1 and 0')


def constants():
    integral=Fraction(sum((-1)**j*comb(6,j)*(3-j)**5 for j in range(4)),factorial(5))
    assert integral==Fraction(11,20)
    val,err=quad(lambda x: np.sinc(x)**6,-60,60,points=np.arange(-59,60),limit=300)
    assert abs(val-float(integral))<1e-9
    upper=162-27*integral**3
    print('sinc sixth integral',integral,val,'upper',upper,float(upper))
    for R in (8,32,128,512):
        x,w=np.polynomial.legendre.leggauss(24)
        v=np.arange(R)[:,None]+(1+x)/2
        i=np.sum(np.sinc(v)**6*(1-v/R)**6*w)
        print('smoothed iid upper, R',R,'integral',float(i),'bound',162-27*i**3)
    assert [(a,b) for a in range(6,27,6) for b in range(30,100,6)
            if 109<=(27-a)*(b-27)<162]==[(12,36),(18,42),(24,66),(24,72),(24,78)]
    probs=(Fraction(2,3),Fraction(1,3))
    mu=sum(x*t for x,t in zip([6,24],probs))
    assert mu==12 and sum((x-mu)**2*t for x,t in zip([6,24],probs))==6*mu
    assert 20**2<4*6*18 and (24+6-12-Fraction(24*6,12))==6
    print('E3 rational Gaussian level witness',probs,'mean',mu,'variance',6*mu)
    ps=[Fraction(n,27) for n in (19,6,2)]
    assert sum(ps)==1 and sum(x*t for x,t in zip([6,18,24],ps))==10
    assert sum((x-10)**2*t for x,t in zip([6,18,24],ps))==40
    print('E3 scalar density witness',ps,'mean 10, variance 40')
    for prime,e in [(3,3),(5,3),(5,4),(7,2)]:
        m=prime**e
        step=prime**((e+1)//2)
        def f(x):
            return (3*x**4+2*x*x+x+7)%m
        for x in range(m):
            assert all((f(x+t)+f(x-t)-2*f(x))%m==0 for t in range(0,m,step))
        print('prime-power graph',prime,e,'forced multiplicity',m//step)


if __name__=='__main__':
    constants()
    weighted_system()
    two_level_planes()
    witness_audit()
    print('PASS')
