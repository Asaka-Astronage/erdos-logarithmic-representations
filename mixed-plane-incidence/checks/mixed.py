"""Finite old-vs-new experiment. Requires Python 3, numpy, scipy and c++.
The independently written code reproduces the coordinate menu in the Mac notes.
Usage: python mixed.py [--mac-ref /path/to/stage_results.json] [--save file.json]
"""
import argparse,ctypes as ct,subprocess,tempfile,json
from pathlib import Path
import numpy as np
from scipy import fft
HERE=Path(__file__).resolve().parent
primes=(11,23,47,97,197,397)
def slopes(p):
    w=min(set(range(1,p))-{i*i%p for i in range(p)}-{p-1,p-3,-pow(3,-1,p)%p})
    return 1,w,2*w*pow(1+w,-1,p)%p

def table(p,M,a=0,b=0):
    t=np.arange(p)
    out=np.zeros((p,p),dtype=np.int64)
    for e,s in zip((1,-1,0),slopes(p)):
        xy=np.stack((t+e*a,s*t*t+e*b))
        out[tuple((M@xy)%p)]=1
    return out

def menu(p,D):
    rng=np.random.default_rng(9900+p)
    f=fft.rfftn(D)
    records=[]
    for j in range(48):
        M=np.eye(2,dtype=np.int64)
        if j:
            while True:
                M=rng.integers(p,size=(2,2))
                if (M[0,0]*M[1,1]-M[1,0]*M[0,1])%p:break
        test=fft.irfftn(f*fft.rfftn(table(p,M)),s=D.shape)
        g=np.rint(test).astype(np.int64)
        assert np.max(np.abs(g-test))<1e-5
        records.append((int(g.max()),int((g*g).sum()),j,M))
    return min(records),[v[0] for v in records]

def direct(D,U,p):
    # No floating point in the verification of a chosen row.
    ans=np.zeros((p,p),dtype=np.int64)
    for v in np.argwhere(U):ans+=np.roll(D,tuple(v),axis=(0,1))
    return ans

def field_history(history,p):
    old=np.zeros((p,p),dtype=np.int64)
    t=np.array(list(history),dtype=np.int64)
    old[t%p,(t//p)%p]=1
    return old

def extend(history,p,new):
    x,y=np.nonzero(new)
    for t in np.unique(np.r_[x+p*y,x+p*y-p]%(p*p)):
        history.update(int(t)+s*p*p for s in range(1,18))

def shears(d,p):
    x,y=np.nonzero(d);f=np.empty((3,p,p),dtype=np.int64)
    for j,k in enumerate(slopes(p)):
        sy=(y+k*x*x)%p
        for h in range(p):
            f[j,h]=np.bincount((sy-2*k*h*x+k*h*h)%p,minlength=p)
    return f

def choose(p,history,offset,reference=None):
    D=field_history(history,p)
    (cap,energy,j,M),caps=menu(p,D)
    if reference:
        assert caps==reference['all_caps'] and M.tolist()==reference['matrix']
        assert cap==reference['best'] and len(history)==reference['past']
    # Pull back old points by M^-1. Matrix indices enumerate test points z and read D(Mz).
    z=np.indices((p,p)).reshape(2,-1)
    d=np.ascontiguousarray(D[tuple(M@z%p)].reshape(p,p))
    f=shears(d,p)
    before=f.sum(axis=0)-2*d
    assert int(before.max())==cap and (before**2).sum()==energy
    assert np.array_equal(before,direct(D,table(p,M),p)[tuple(M@z%p)].reshape(p,p))
    res=np.zeros(6,dtype=np.int64)
    offset(p,*slopes(p)[1:],0,d.ctypes.data,f.ctypes.data,res.ctypes.data)
    a,b,best,energy2,duplicates,ways=map(int,res)
    U=table(p,M,a,b)
    assert U.sum()==3*p-duplicates and 0<=duplicates<=6
    mixed=direct(D,U,p);pair=direct(U,U,p)
    assert mixed.max()==best<=cap and (mixed**2).sum()==energy2
    assert mixed.sum()==U.sum()*D.sum()
    assert pair.min()>=1 and pair.max()<=18 and pair.sum()==U.sum()**2
    control=np.zeros(6,dtype=np.int64)
    offset(p,*slopes(p)[1:],1,d.ctypes.data,f.ctypes.data,control.ctypes.data)
    a0,b0,peak0,e0,m0,n0=map(int,control)
    U0=table(p,M,a0,b0)
    assert U0.sum()==3*p-2 and m0==2 and best<=peak0<=cap
    test0=direct(D,U0,p); pair0=direct(U0,U0,p)
    assert test0.max()==peak0 and (test0**2).sum()==e0
    assert pair0.min()>=1 and pair0.max()<=18
    record=dict(equal_size_offset=[a0,b0],equal_size_peak=peak0,equal_size_choices=n0,p=p,past=len(history),distinct=int(D.sum()),base=cap,selected=j,
                M=M.tolist(),branch_caps=[int(g.max()) for g in f],offset=[a,b],
                new_peak=best,new_energy=energy2,new_size=int(U.sum()),
                new_mean=float(mixed.mean()),self_min=int(pair.min()),self_peak=int(pair.max()),
                number_of_minimizing_offsets=ways)
    print(f"{p:3d} {len(history):6d} {record['distinct']:6d} | {cap:3d} {peak0:3d} {best:3d} | {a:3d} {b:3d} | {record['new_size']:4d} {record['new_mean']:8.3f} | {pair.min():2d} {pair.max():2d} | {ways:5d} | {record['branch_caps']}",flush=True)
    return record,table(p,M),U

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--mac-ref',type=Path)
    ap.add_argument('--save',type=Path)
    opt=ap.parse_args()
    refs=[None]*len(primes)
    if opt.mac_ref:refs=json.loads(opt.mac_ref.read_text())
    assert len(refs)==len(primes)
    output={}
    with tempfile.TemporaryDirectory() as d:
        so=str(Path(d)/'relative.so')
        subprocess.run(['c++','-O3','-std=c++17','-fPIC','-shared',str(HERE/'translations.cpp'),'-o',so],check=True)
        func=ct.CDLL(so).best_offset
        func.argtypes=[ct.c_int]*4+[ct.c_void_p]*3;func.restype=None
        for title in ['frozen','greedy']:
            print(title, 'p past distinct | base same new | offset | size mean | self | #min | branch maxima')
            hist=set();out=[]
            for p,r in zip(primes,refs):
                row,old,new=choose(p,hist,func,r if title=='frozen' else None)
                out.append(row)
                extend(hist,p,old if title=='frozen' else new)
            output[title]=out
    if opt.save:opt.save.write_text(json.dumps(output,indent=2)+'\n')
    print('PASS. Exact direct mixed and self-sum checks on each chosen table.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('No -O')
    main()
