"""Finite Gaussian-integer witnesses in three prescribed angular sectors."""
import csv
import math
from collections import defaultdict
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def mul(z,w):
    a,b=z; c,d=w
    return a*c-b*d, a*d+b*c
def val(i):
    # c=1/4, h=1/3. The tail differs from (3i+1)^2/36 by less than 3.
    if i < 20:
        return i
    return (3*i+1)**2//36 + (7*i+5)%5-2

def witnesses():
    p,q=1,3
    factors=[]
    for prime in range(5,300,4):
        if any(prime%d==0 for d in range(2,math.isqrt(prime)+1)):
            continue
        a,b=next((i,math.isqrt(prime-i*i)) for i in range(1,math.isqrt(prime)+1)
                 if math.isqrt(prime-i*i)**2==prime-i*i)
        factors.append((a,b))
        if len(factors)==16:
            break
    norm=math.prod(x*x+y*y for x,y in factors)
    points=[(1,0)]
    for a,b in factors:
        points=[mul(z,(a,v)) for z in points for v in (b,-b)]
    octant=sorted({tuple(sorted(map(abs,z),reverse=True)) for z in points})
    assert len(octant)==2**15
    delta=.025
    grouped=defaultdict(list)
    for x,y in octant:
        grouped[int(math.atan2(y,x)/delta),x%q,y%q].append((x,y))
    (anglebin,rx,ry),block=max(grouped.items(),key=lambda item:len(item[1]))
    phi=(anglebin+.5)*delta
    steps=round(10*q/delta)
    outputs=[]; pairs=[]
    for numerator in (1,5,9):
        u=numerator/10
        theta=math.acos(u/math.sqrt(2))-math.pi/4
        theta_w=theta-phi
        # Search one complete q by q block of possible multipliers around the target.
        a0=round(steps*math.cos(theta_w)); b0=round(steps*math.sin(theta_w))
        candidates=[(a,b) for a in range(a0-q,a0+q+1) for b in range(b0-q,b0+q+1)
                    if all(v%q==p for v in mul((a,b),(rx,ry)))]
        w=min(candidates,key=lambda z:(z[0]-a0)**2+(z[1]-b0)**2)
        by_n=defaultdict(list)
        for z in block:
            x,y=mul(z,w)
            assert x*x+y*y==norm*(w[0]**2+w[1]**2)
            assert all((v-p)%q==0 for v in (x,y)) and x>y>p
            i,j=(y-p)//q,(x-p)//q
            k=j-i
            # Exact integer comparisons certify u-0.025 <= k/rho <= u+0.025.
            assert (4*numerator-1)**2*(i*i+j*j) <= (40*k)**2 <= (4*numerator+1)**2*(i*i+j*j)
            by_n[val(i)+val(j)].append((i,j))
        n,hits=max(by_n.items(),key=lambda item:(len(item[1]),-item[0]))
        assert len(set(j-i for i,j in hits))==len(hits)
        outputs.append(dict(target_u=u,width=delta,squarefree_norm=norm,mult_re=w[0],mult_im=w[1],
                            original_sector_points=len(block),different_integer_sums=len(by_n),
                            n=n,confirmed_pairs=len(hits),k_min=min(j-i for i,j in hits),
                            k_max=max(j-i for i,j in hits)))
        pairs.extend(dict(target_u=u,n=n,i=i,j=j,k=j-i,a_i=val(i),a_j=val(j)) for i,j in sorted(hits))
    for name,rows in [('sector_witnesses',outputs),('sector_pairs',pairs)]:
        with (ROOT/'tables'/(name+'.csv')).open('w',newline='') as f:
            writer=csv.DictWriter(f,list(rows[0]));writer.writeheader();writer.writerows(rows)
    return outputs
if __name__=='__main__':
    for row in witnesses():
        print(row)
