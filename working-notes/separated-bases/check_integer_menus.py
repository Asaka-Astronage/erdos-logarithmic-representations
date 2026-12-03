"""Finite obstruction graphs with ordinary digit carries and a fully covered integer band."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

def coefficients(p):
    sq={x*x%p for x in range(1,p)}
    for w in range(2,p):
        if w in sq or w in ((-1)%p,(-3)%p,(-pow(3,-1,p))%p):continue
        z=2*w*pow(1+w,-1,p)%p
        base={1,w,z}
        extras=[]
        for c in range(1,p):
            if c not in base and (-c)%p not in base and c not in extras and (-c)%p not in extras:
                extras.append(c)
                if len(extras)==3:return sorted(base),extras

def parabola(p,c):
    return [p*x+(c*x*x)%p for x in range(p)]

def count(A,B):
    return Counter(x+y for x in A for y in B)

def main():
    for p in (17,23,31):
        base,extra=coefficients(p);q=p*p
        root={v+d+h*q for c in base for v in parabola(p,c) for d in (0,-p) for h in (1,2,3)}
        assert set(range(3*q,6*q))<=set(count(root,root))
        for k in range(4):
            e=extra[k%3]
            P={q+a for a in parabola(p,e)};Q={5*q-a for a in P}
            assert len(P)==len(Q)==p and count(P,Q)[5*q]==p
        states=[['R'],['R','U'],['R','U'],['R','U'],['U']]
        sets=[]
        for i,vs in enumerate(states):
            layer={}
            for v in vs:
                e=extra[(i if v=='R' else i-1)%3]
                raw={q+a for a in parabola(p,e)}
                layer[v]=root|(raw if v=='R' else {5*q-a for a in raw})
            sets.append(layer)
        peaks=[];typed=[];spectra=0
        for i in range(4):
            best=0;bad=0
            for u,v in product(states[i],states[i+1]):
                freq=count(sets[i][u],sets[i+1][v]);spectra+=1
                assert max(freq.values())<=4*19*19 or (u,v)==('R','U')
                if (u,v)==('R','U'):bad=freq[5*q]
                else:best=max(best,max(freq.values()))
                c=extra[(i if u=='R' else i-1)%3];d=extra[(i+1 if v=='R' else i)%3]
                A={q+a for a in parabola(p,c)};B={q+a for a in parabola(p,d)}
                if u=='U':A={5*q-a for a in A}
                if v=='U':B={5*q-a for a in B}
                m=max(count(A,B).values())
                assert (m==p) if (u,v)==('R','U') else (m<=4)
                typed.append(m)
            peaks.append((best,bad))
        print('small p,root size,ordered spectra,legal peak and forbidden target count',p,len(root),spectra,peaks,
              'typed peak range',min(typed),max(typed))
    p=65537;base,extra=coefficients(p);q=p*p
    assert all((a+b)%p for a in base for b in base)
    assert len(set(extra+[-c%p for c in extra]+base))==len(base)+6
    # In the large model the good upper bound is the carry/root proof, the bad pairs are explicit.
    for c in extra:
        P=parabola(p,c)
        assert len(set(P))==p and all((q+a)+(4*q-a)==5*q for a in P)
    good_bound=4*19**2;t=2048
    assert good_bound<t<=p
    prob=[F(1),F(2,3),F(1,2),F(1,3),F(0)]
    assert all(prob[i]*(1-prob[i+1])==F(1,3) for i in range(4))
    paths=list(product(('R','U'),repeat=3))
    assert all(any((a,b)==('R','U') for a,b in zip(('R',)+v,v+('U',))) for v in paths)
    print('p',p,'baseline curves',base,'three interface curves',extra,'analytic good cap',good_bound,
          'bad target',5*q,'explicit bad pairs',p,'t',t,'disjoint witnesses',p//t)
    print('four interfaces,possible paths',len(paths),'failure probabilities','1/3 1/3 1/3 1/3','valid paths 0')
if __name__=='__main__':main()
