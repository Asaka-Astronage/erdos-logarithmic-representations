"""Finite checks of carry deficits and the affine-line contribution to row variance."""
import json
from collections import Counter,defaultdict
from itertools import product

def values(p,coeff,den=(1,)):
    def horner(w,x):
        z=0
        for a in reversed(w):z=(z*x+a)%p
        return z
    return [horner(coeff,x)*pow(t,-1,p)%p if (t:=horner(den,x)) else 0 for x in range(p)]

def rows_at(p,pairs,h):
    rows=[]
    for f,g,s in pairs:
        he=(h-s)%p
        b=(he+s)//p
        F=[(f[x]+g[(he-x)%p]+b)%p for x in range(p)]
        rows.extend(((F,[int(x<=he) for x in range(p)]),
                    ([(y+1)%p for y in F],[int(x>he) for x in range(p)])))
    return rows

def direct(p,pairs,kind):
    m=len(pairs);small=0;mx=0;sq=0;row_min=p
    for h in range(p):
        Y=[0]*p
        for P,I in rows_at(p,pairs,h):
            for x,j in enumerate(I):Y[P[x]]+=j
        assert sum(Y)==m*p
        small+=sum(y<m for y in Y);mx=max(mx,max(Y));sq+=sum((y-m)**2 for y in Y)
        row_min=min(row_min,sum(y<m for y in Y))
    print(json.dumps(dict(test='deficits',kind=kind,p=p,channels=m,below=small,total=p*p,peak=mx,
                          variance_numerator=sq,minimum_row_deficits=row_min)),flush=True)

def line_check(p,pairs):
    perms=[tuple((a*x+b)%p for x in range(p)) for a in range(1,p) for b in range(p)]
    checked=0;nonlinear_classes=0;imbalanced_rows=0
    for h in range(p):
        rows=rows_at(p,pairs,h);groups=defaultdict(list)
        for i,(P,I) in enumerate(rows):
            choices=[tuple(P[x] for x in L) for L in perms]
            key=min(choices)
            groups[key].append((i,[L for L,k in zip(perms,choices) if k==key]))
        grouped=0;balance=[]
        for Q,parts in groups.items():
            r=len(parts[0][1]);G=[0]*p
            for i,ls in parts:
                assert len(ls)==r
                I=rows[i][1];n=sum(I)
                for L in ls:
                    for x,y in enumerate(L):G[x]+=p*I[y]-n
            assert sum(z*z for z in G)%r==0
            grouped+=sum(z*z for z in G)//r
            if any((Q[x]-Q[0]-(Q[1]-Q[0])*x)%p for x in range(p)):
                nonlinear_classes+=1
                balance.append(sum(1 if i%2==0 else -1 for i,ls in parts))
        linear=0
        for P,I in rows:
            for Q,J in rows:
                for L in perms:
                    if all(P[x]==Q[y] for x,y in enumerate(L)):
                        linear+=sum((p*I[x]-sum(I))*(p*J[y]-sum(J)) for x,y in enumerate(L))
        assert linear==grouped
        if balance:
            assert any(balance)
            imbalanced_rows+=1
        checked+=1
    print(json.dumps(dict(test='affine_class_identity',p=p,rows=checked,nonlinear_classes=nonlinear_classes,
                          rows_with_imbalanced_class=imbalanced_rows)),flush=True)

def orbit_check(p):
    perms=[tuple((a*x+b)%p for x in range(p)) for a in range(1,p) for b in range(p)]
    seen=set();orbits=0
    for P in product(range(p),repeat=p):
        if P in seen:continue
        orb={tuple(P[x] for x in L) for L in perms};seen.update(orb)
        if all((P[x]-P[0]-(P[1]-P[0])*x)%p==0 for x in range(p)):continue
        orbits+=1
        assert tuple((v+1)%p for v in P) not in orb
    print(json.dumps(dict(test='all_nonlinear_functions',p=p,input_affine_orbits=orbits,total_functions=len(seen))),flush=True)
if __name__=='__main__':
    for p in (3,5):orbit_check(p)
    for p in (7,11,19,43,101,251,509):
        quadratic=values(p,[0,0,1]);opposite=[-z%p for z in quadratic]
        cubic=values(p,[0,1,2,1]);quartic=values(p,[0,2,3,2,1])
        reciprocal=values(p,[1],[0,1]);rational=values(p,[1,1,2],[1,1,1])
        identity=list(range(p));triple=[3*x%p for x in identity]
        for kind,pairs in [
            ('rational',[(reciprocal,rational,0)]),
            ('quartic_and_cubic',[(quartic,cubic,0),(cubic,cubic,2),(quadratic,opposite,5)]),
            ('opposite_and_linear',[(quadratic,opposite,0),(opposite,quadratic,1),(triple,identity,4)]),
            ('affine_telescoping',[([i*x%p for x in identity],[(i+1)*x%p for x in identity],0) for i in [0]])]:
            direct(p,pairs,kind)
        if p in (7,11):line_check(p,[(quartic,cubic,0),(cubic,cubic,2),(quadratic,opposite,5)])
