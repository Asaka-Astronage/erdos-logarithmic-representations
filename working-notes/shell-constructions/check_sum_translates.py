"""Count intersections of translated two-line product sets in both characteristics."""
import json
import math
import random
from check_singer import Field,singer_orbit

def data(p,d):
    f=Field(p,d)
    points,abc=singer_orbit(f,14277)
    m=f.q*f.q+f.q+1
    line={z for v,z in points.items() if not v[2]}
    support={(x+y)%m for x in line for y in line}
    return m,support


def test(p,d):
    rnd=random.Random(105)
    m,s=data(p,d)
    full=(1<<m)-1
    b=sum(1<<x for x in s)
    shifts=[((b<<h)|(b>>(m-h))) & full for h in range(m)] if m<6000 else None
    def shifted(h):
        return shifts[h] if shifts else ((b<<h)|(b>>(m-h))) & full
    q=p**d
    rows=[]
    for t in (2,3,4,5,6,8):
        if t>m:continue
        lo=m;hi=0
        if t==2: choices=([h] for h in range(1,m))
        elif t==3 and m<=273: choices=([i,j] for i in range(1,m) for j in range(1,i))
        else:choices=(rnd.sample(range(1,m),t-1) for trial in range(1800))
        arg=[];samples=0
        for hs in choices:
            z=b
            for h in hs:z &= shifted(h)
            k=z.bit_count();samples+=1
            if k<lo: lo,arg=k,hs
            hi=max(hi,k)
        rows.append(dict(t=t,samples=samples,min=lo,max=hi,witness=arg,
                         expected=m/2**t,error_bound_ratio=max(abs(lo-m/2**t),abs(hi-m/2**t))/(t*q**1.5)))
    return dict(p=p,d=d,q=q,modulus=m,support=len(s),rows=rows)

if __name__=='__main__':
    for p,d in ((2,2),(3,1),(5,1),(2,3),(3,2),(2,4),(5,2),(31,1),(2,5),(3,3),(2,6),(127,1),(2,7)):
        print(json.dumps(test(p,d)),flush=True)
