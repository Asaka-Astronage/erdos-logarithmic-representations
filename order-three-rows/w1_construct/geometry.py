from math import isqrt
from bench import *


def factors(m):
    return [i for i in range(1,isqrt(m)+1) if m%i==0]


def prime_factors(m):
    ans=[]
    for i in range(2,isqrt(m)+1):
        if m%i==0:
            ans.append(i)
            while m%i==0:
                m//=i
    if m>1:
        ans.append(m)
    return ans


class Field:
    """Polynomial basis 1,T,T^2 with T^3=-a*T-b, discrete logs of a primitive g."""
    def __init__(self,p):
        self.p=p
        self.order=n=p**3-1
        self.a,self.b=next((a,b) for a in range(p) for b in range(1,p)
                           if all((t**3+a*t+b)%p for t in range(p)))
        div=prime_factors(n)
        self.g=next((a,b,0) for b in range(1,p) for a in range(p)
                    if all(self.power((a,b,0),n//q)!=(1,0,0) for q in div))
        vals=np.empty((n,3),dtype=np.int64)
        v=(1,0,0)
        for e in range(n):
            vals[e]=v
            v=self.mul(v,self.g)
        assert v==(1,0,0)
        self.val=vals
        self.log=np.full(p**3,-1,dtype=np.int64)
        self.log[(vals[:,0]*p+vals[:,1])*p+vals[:,2]]=np.arange(n)
        assert np.count_nonzero(self.log==-1)==1

    def mul(self,x,y):
        i,j,k=x; u,v,w=y
        a,b,p=self.a,self.b,self.p
        s,t=j*w+k*v,k*w
        return ((i*u-b*s)%p,(i*v+j*u-a*s-b*t)%p,(i*w+j*v+k*u-a*t)%p)

    def power(self,x,m):
        y=(1,0,0)
        while m:
            if m%2:
                y=self.mul(y,x)
            x=self.mul(x,x)
            m//=2
        return y


def group_metrics(f, q, reps):
    p=f.p; width=f.order//q
    a=np.concatenate([f.val[(np.arange(q)*width+r)%f.order] for r in reps])
    # Multiplication by H acts freely on every nonzero sum orbit.
    counts=np.zeros(width+1,dtype=np.int64)
    orbit=np.where(f.log==-1,width,f.log%width)
    for r in reps:
        v=f.val[r]
        for block in np.array_split(a,max(1,(len(a)**2+149999)//150000)):
            i,j,k=[(v[l]+block[:,l,None]+a[:,l])%p for l in range(3)]
            counts+=np.bincount(orbit[(i*p+j)*p+k].ravel(),minlength=width+1)
    counts[-1]*=q
    assert q*counts[:-1].sum()+counts[-1]==len(a)**3
    miss=q*int((counts[:-1]==0).sum())+int(counts[-1]==0)
    if len(a)<120:
        check=set_counts(a,p)
        assert (check==counts[orbit]).all()
    return dict(name=('norm_H' if len(reps)==1 else 'norm_3cosets')+f'_{q}',p=p,n=len(a),
                n_over_p=f'{len(a)/p:.8f}',max_R=int(counts.max()),plane=plane_max(a,p),
                miss=miss,miss_frac=f'{miss/p**3:.10f}')


def main():
    rows,fields=[],[]
    for p in PRIMES:
        f=Field(p); n=p*p+p+1
        fields.append(dict(p=p,a=f.a,b=f.b,g0=f.g[0],g1=f.g[1],g2=f.g[2]))
        q=max(factors(n))
        for h in sorted({q,n//q}-{1}):
            rows.append(group_metrics(f,h,[0]))
            if h<=4*p:
                rows.append(group_metrics(f,h,[0,1,2]))
        axis=np.arange(p)
        trace_line=array(3*axis%p,0*axis,0*axis)
        rows.append(metrics('scalar_trace',p,[trace_line])[0])
        rows.append(metrics('subfield_units',p,[trace_line[1:]])[0])
        exps=np.arange(p)*(p-1)
        for name,pts in [('singer_segment',[f.val[exps]]),
                         ('singer_3segments',[f.val[exps+j] for j in range(3)])]:
            rows.append(metrics(name,p,pts)[0])
        # Digits in the base-p expansion of log_g(t+T).
        logs=f.log[(np.arange(p)*p+1)*p]
        digits=array(logs%p,logs//p%p,logs//p**2)
        shifts=[(0,0,0),(2,3,5),(7,1,4)]
        for name,pts in [('BC_digits',[digits]),('BC_3shifts',[digits+v for v in shifts])]:
            rows.append(metrics(name,p,pts)[0])
        t=np.arange(p)
        chi=np.array([0 if x==0 else (1 if pow(x,(p-1)//2,p)==1 else -1) for x in range(p)])
        parts=[array(t,(2+chi)*t*t,(4+j*chi)*t**3+j*t) for j in (1,2,3)]
        rows.append(metrics('chi_splice',p,parts)[0])
        print(p,flush=True)
    write_csv('geometry.csv',rows); write_csv('fields.csv',fields)

if __name__=='__main__':
    main()
