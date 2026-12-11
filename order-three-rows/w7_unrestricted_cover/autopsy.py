"""Exact incidence/spectral certificates, moments, and uniform fixed-size benchmark."""
from fractions import Fraction
from itertools import product
import json
import csv
from math import factorial, prod, expm1
from functools import lru_cache
from pathlib import Path
import numpy as np
from scipy.special import logsumexp
from scaling import direct, energy, HERE

def partitions(n):
    if n == 0:
        yield ()
        return
    for part in partitions(n-1):
        yield part+((n-1,),)
        for i, block in enumerate(part):
            yield part[:i]+(block+(n-1,),)+part[i+1:]

@lru_cache(maxsize=None)
def uniform_moment(p,k):
    """E |F(nonzero)|^6. Injectivity is imposed by partition inversion."""
    n = p**3
    ans = Fraction(0)
    for pi in partitions(6):
        b = len(pi)
        weights = [sum(1 if i<3 else -1 for i in block) for block in pi]
        terms = 0
        for rho in partitions(b):
            if all(sum(weights[i] for i in block) % p == 0 for block in rho):
                terms += n**len(rho)*prod((-1)**(len(g)-1)*factorial(len(g)-1) for g in rho)
        ans += Fraction(prod(range(k-b+1,k+1)),prod(range(n-b+1,n+1)))*terms
    return ans

def histogram(values):
    return np.bincount(values.ravel()).tolist()

def rank_mod(a,p):
    a = a.copy()%p
    i = 0
    for j in range(a.shape[1]):
        nz = np.flatnonzero(a[i:,j])
        if not len(nz):
            continue
        row = i + nz[0]
        a[[i,row]] = a[[row,i]]
        a[i] = a[i]*pow(int(a[i,j]),-1,p)%p
        a[i+1:] = (a[i+1:]-a[i+1:,j,None]*a[i])%p
        i += 1
    return i

def stabilizer_order(points, signatures, p):
    # Choose a frame with few possible images. Its ordered image determines the map.
    classes = [[i for i,s in enumerate(signatures) if s == sig] for sig in signatures]
    frame = []
    for i in sorted(range(len(points)), key=lambda j: len(classes[j])):
        trial = points[frame+[i]]
        if rank_mod(trial[1:] - trial[0],p) == len(frame):
            frame.append(i)
        if len(frame) == 4:
            break
    assert len(frame) == 4
    def inverse(m):
        cols = np.column_stack([np.cross(m[1],m[2]),np.cross(m[2],m[0]),np.cross(m[0],m[1])])
        return cols*pow(int(m[0]@cols[:,0]),-1,p)%p
    src = points[frame]
    coords = (points-src[0])@inverse(src[1:]-src[0])%p
    ids = np.array([p*p,p,1])
    target = set(points@ids)
    order = 0
    for idx in product(*(classes[i] for i in frame)):
        if len(set(idx)) < 4:
            continue
        dst = points[list(idx)]
        mapped = (dst[0]+coords@(dst[1:]-dst[0]))%p
        order += int(set(mapped@ids) == target)
    return order

def analyze(p, points, label, archive):
    n,k = p**3,len(points)
    f,pair,r = direct(points,p)
    rh = np.array(histogram(r))
    normals = np.array([(1,a,b) for a,b in product(range(p),repeat=2)]+
                       [(0,1,a) for a in range(p)]+[(0,0,1)])
    dots = normals@points.T %p
    counts = np.array([np.bincount(d,minlength=p) for d in dots])
    archive[label] = counts.astype(np.uint16)
    # DFT on plane offsets covers every nonzero frequency once.
    amps = abs(np.fft.fft(counts,axis=1)[:,1:]).ravel()
    total6 = n*energy(r)-k**6
    assert abs(float(np.sum(amps**6))-total6) < 1.e-10*max(total6,1)
    assert sum(histogram(counts)) == n+p*p+p
    amp2 = np.abs(np.fft.fftn(f))**2
    dif = np.rint(np.fft.ifftn(amp2).real).astype(int)
    assert dif[0,0,0] == k
    signatures = [tuple(np.bincount(col,minlength=int(counts.max())+1))
                  for col in np.take_along_axis(counts,dots,axis=1).T]
    multiplicity = {sig: signatures.count(sig) for sig in set(signatures)}
    singles = points[[multiplicity[s] == 1 for s in signatures]]
    fixed_rank = rank_mod((singles[1:]-singles[:1]).reshape(-1,3),p) if len(singles) else -1
    def poly_dim(degree):
        exps = [e for e in product(range(degree+1),repeat=3) if sum(e)<=degree]
        m = np.column_stack([np.prod(points**e%p,axis=1)%p for e in exps])
        return len(exps)-rank_mod(m,p)
    mu = k**3/n
    var = total6/n**2
    skew = float(np.mean((r-mu)**3)/var**1.5)
    bench = (n-1)*uniform_moment(p,k)
    vals = np.arange(len(rh))
    th = [.02,.05,.10,.25,.5,1.]
    moments = {str(t):[float(logsumexp(t*vals,b=rh)-np.log(n)),
                       mu*expm1(t),mu/6*expm1(6*t)] for t in th}
    return dict(label=label,p=p,k=k,mu=mu,var=var,skew=skew,
                raw_powers_1_to_4=[sum(int(i)**j*int(h) for i,h in enumerate(rh))
                                   for j in range(1,5)],
                triple_hist=rh.tolist(), pair_hist=histogram(pair), plane_hist=histogram(counts),
                tail_counts_ge=np.cumsum(rh[::-1])[::-1].tolist(),log_mgfs=moments,
                sum_nonzero_six=total6, random_sum_nonzero_six=str(bench),
                energy_to_uniform=float(total6/bench),delta_max=int(dif.ravel()[1:].max()),
                translation_stabilizer=int((dif==k).sum()),singleton_points=len(singles),
                affine_stabilizer=stabilizer_order(points,signatures,p),
                singleton_affine_rank=fixed_rank if len(singles) else -1,
                affine_rank=rank_mod(points[1:]-points[0],p),
                polynomial_kernel_dims=[poly_dim(d) for d in (2,3)],
                zero_frequencies=int((np.ptp(counts,axis=1)==0).sum()*(p-1)),
                abs_F_quantiles=np.quantile(amps,[0,.25,.5,.75,.90,.99,1]).tolist())

def main():
    archive, rows = {}, []
    w5 = HERE.parent/'w5_nonpoisson_cover'
    info = {(int(d['p']),int(d['k'])):d for d in csv.DictReader((w5/'local_search.csv').open())
            if d['method']=='exchange'}
    def append(p,pts,label,ref):
        a = analyze(p,pts,label,archive)
        for short, name in [('S','pair_hist'),('T','triple_hist'),('P','plane_hist')]:
            assert int(ref[short]) == len(a[name])-1
        assert a['triple_hist'][0] == int(ref['holes'])
        if 'hist' in ref:
            assert a['triple_hist'] == ref['hist']
        rows.append(a)
    for key,pts in json.loads((w5/'exchange_points.json').read_text()).items():
        p,k = map(int,key.split(','))
        append(p,np.array(pts),f'w5_{p}_{k}',info[p,k])
    for row in json.loads((HERE.parent/'w6_exp_moment_rows/rows.json').read_text()):
        p,m = row['p'],row['m']
        def xyz(ids):
            return np.column_stack(np.unravel_index(ids,(p,)*3))
        append(p,xyz(row['free']['points']),f'w6_free_{p}_{m}',row['free'])
        ids = np.unique(row['exact']['factors'])
        append(p,xyz(ids),f'w6_union_{p}_{m}',row['exact']['best']['union'])
    (HERE/'autopsy.json').write_text(json.dumps(rows,indent=1)+'\n')
    np.savez_compressed(HERE/'spectra.npz',**archive)
    print('verified',len(rows),'witnesses')

if __name__ == '__main__':
    main()
