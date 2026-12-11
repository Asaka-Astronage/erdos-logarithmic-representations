"""Balanced norm subgroups, selected by size alone. No ambient logarithm table."""
from math import isqrt
from geometry import Field, prime_factors
from bench import PRIMES, np, plane_max, write_csv


def norm_row(p,q):
    f=Field.__new__(Field)
    f.p=p
    f.a,f.b=next((a,b) for a in range(p) for b in range(1,p)
                 if all((t**3+a*t+b)%p for t in range(p)))
    target_order=p**3-1
    for i in range(1,p**3):
        g=f.power((i%p,i//p%p,i//p**2),target_order//q)
        if all(f.power(g,q//l)!=(1,0,0) for l in prime_factors(q)):
            break
    else:
        raise ValueError("no generator")
    H=np.empty((q,3),dtype=np.int64)
    v=(1,0,0)
    for i in range(q):
        H[i]=v
        v=f.mul(v,g)
    assert v==(1,0,0) and len(np.unique(H,axis=0))==q
    # v^q identifies the multiplicative H-orbit of v exactly.
    keys=[]
    for block in np.array_split(H,max(1,(q*q+69999)//70000)):
        a,b,c=((H[:,i]+block[:,i,None]+int(i==0)).ravel()%p for i in range(3))
        u,v,w=f.power((a,b,c),q)
        keys.append((u*p+v)*p+w)
    k,n=np.unique(np.concatenate(keys),return_counts=True)
    zero=int(n[0])*q if k[0]==0 else 0
    nz=n[k!=0]
    miss=p**3-int(zero>0)-q*len(nz)
    assert zero+q*nz.sum()==q**3
    return dict(p=p,q=q,n_over_p=f'{q/p:.8f}',max_R=max(zero,int(nz.max())),
                max_R_nonzero=int(nz.max()),R_zero=zero,plane=plane_max(H,p),
                miss=miss,miss_frac=f'{miss/p**3:.10f}')


def main():
    rows=[]
    for p in list(PRIMES)+list(range(73,380,2)):
        if any(p%i==0 for i in range(2,isqrt(p)+1)):
            continue
        for q in range(2*p,4*p+1):
            if (p*p+p+1)%q==0:
                rows.append(norm_row(p,q))
                print(p,q,flush=True)
    write_csv('norm_stress.csv',rows)

if __name__=='__main__':
    main()
