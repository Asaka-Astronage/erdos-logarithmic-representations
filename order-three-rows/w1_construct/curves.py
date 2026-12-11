from itertools import product
from bench import *


def pole_curves(p):
    curves, tangents = [], []
    for a,b in [(0,1),(2,4),(3,6)]:
        t=np.array([n for n in range(p) if n not in (a,b)])
        a1,b1=[np.array([pow(int(x-h),-1,p) for x in t]) for h in (a,b)]
        curves.append(array(t,a1,b1))
        tangents.append(array(t*0+1,-a1*a1,-b1*b1)%p)
    return curves,tangents


def dickson(p):
    curves, tangents = [], []
    t=np.arange(p)
    for i,a in enumerate([1,2,3]):
        ix=np.roll(np.arange(3),i)
        curves.append(array(t,t*t,t**5-5*a*t**3+5*a*a*t)[:,ix]%p)
        tangents.append(array(t*0+1,2*t,5*t**4-15*a*t*t+5*a*a)[:,ix]%p)
    return curves,tangents


def torus7(p,two_poles):
    # Cubing in F_p[s]/(s^2+3), modulo scalar multiples.
    d=-3
    raw_a=np.array([0,3*d,0,1])
    raw_b=np.array([d,0,3,0])
    t=np.array([j for j in range(p) if (j*j-d)%p and (j or not two_poles)])
    def key(a,b):
        return int(a*pow(int(b),-1,p)%p) if b%p else p
    def pmul(x,y):
        a,b=x; c,e=y
        return ((a*c+d*b*e)%p,(a*e+b*c)%p)
    classes=set()
    for h in [(1,0)]+[(j,1) for j in range(p) if (j*j-d)%p]:
        classes.add(key(*pmul(pmul(h,h),h)))
    occupied=set()
    colors=[]
    for h in [(1,0)]+[(j,1) for j in range(p) if (j*j-d)%p]:
        if key(*h) in occupied:
            continue
        colors.append(h)
        occupied.update(key(*pmul(h,(q,1) if q<p else (1,0))) for q in classes)
    assert len(colors)==3
    k=next(k for k in range(1,p) if pow((-k)%p,(p-1)//2,p)==p-1)
    ti=np.array([pow(int(j),-1,p) for j in t]) if two_poles else None
    curves,tangents=[],[]
    for a,b in colors:
        A,B=(a*raw_a+d*b*raw_b)%p,(b*raw_a+a*raw_b)%p
        cols,ders=[],[]
        for coeff in [np.convolve(A,A),np.convolve(A,B),np.convolve(B,B)]:
            val=np.zeros_like(t)
            der=np.zeros_like(t)
            for j,c in enumerate(coeff):
                c=int(c)%p
                val=(val+c*pow(j+1,-1,p)*np.array([pow(int(x),j+1,p) for x in t]))%p
                der=(der+c*np.array([pow(int(x),j,p) for x in t]))%p
                if two_poles:
                    val=(val+k*c*pow(j-7,-1,p)*np.array([pow(int(x),7-j,p) for x in ti]))%p
            cols.append(val)
            if two_poles:
                der=der*(1+k*np.array([pow(int(x),8,p) for x in ti]))%p
            ders.append(der)
        curves.append(array(*cols)); tangents.append(array(*ders))
    return curves,tangents


def elliptic(p):
    pts=[(x,y) for x,y in product(range(p),repeat=2) if (y*y-x**3+x)%p==0]
    e=np.array([(x,y,x*x%p) for x,y in pts])
    # Ordered affine pairs P,Q for which S=-(P+Q) is affine. Tangents
    # handle P=Q. All three points lie on y=m x+b with multiplicities.
    images=set(); cnt=0
    for (x,y),(w,z) in product(pts,repeat=2):
        if w==x and (z+y)%p==0:
            continue
        m=((z-y)*pow(w-x,-1,p) if w!=x else (3*x*x-1)*pow(2*y,-1,p))%p
        s=(m*m-x-w)%p
        r=(y+m*(s-x))%p
        key=((x+w+s)%p,(y+z+r)%p,(x*x+w*w+s*s)%p)
        b=(y-m*x)%p
        # Vieta on x^3-m^2 x^2+(-1-2mb)x-b^2
        assert key==(m*m%p,(m**3+3*b)%p,(m**4+2+4*m*b)%p)
        images.add(key); cnt+=1
    return e,cnt,len(images)


def main():
    rows,fold,group=[],[],[]
    for p in PRIMES:
        for name,fun in [('poles',pole_curves),('D5',dickson),
                ('torus7',lambda p:torus7(p,False)),('torusLaurent',lambda p:torus7(p,True))]:
            curves,tan=fun(p)
            row,_=metrics(name,p,curves); rows.append(row)
            col=sum_counts(curves,p)
            fold.append(dict(name=name,p=p,domain=len(curves[0])*len(curves[1])*len(curves[2]),
                jac_zero=zeros(tan,p),colored_max=int(col.max()),colored_miss=int((col==0).sum()),
                colored_miss_frac=f'{(col==0).mean():.8f}'))
        e,cnt,nimg=elliptic(p)
        for name,parts in [('E',[e]),('E_rotations',[e,e[:,[1,2,0]],e[:,[2,0,1]]])]:
            rows.append(metrics(name,p,parts)[0])
        group.append(dict(p=p,affine_E=len(e),ordered_group_zero=cnt,distinct_vector_sums=nimg))
        print(p,flush=True)
    write_csv('curves.csv',rows); write_csv('folds.csv',fold); write_csv('elliptic.csv',group)

if __name__=='__main__':
    main()
