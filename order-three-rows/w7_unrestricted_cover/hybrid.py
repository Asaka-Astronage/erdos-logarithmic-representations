"""Moment curve plus a uniform fixed-size subset of its complement."""
from itertools import product
import json
import numpy as np
from scipy.special import logsumexp
from scaling import direct, stats, HERE

def points(p,k,seed):
    t = np.arange(p)
    core = np.column_stack((t,t*t%p,t**3%p))
    ids = np.ravel_multi_index(core.T,(p,)*3)
    outside = np.ones(p**3,dtype=bool)
    outside[ids] = False
    rng = np.random.default_rng(seed)
    extra = rng.choice(np.flatnonzero(outside),k-p,replace=False)
    return np.vstack((core,np.column_stack(np.unravel_index(extra,(p,)*3))))

if __name__=='__main__':
    with (HERE/'hybrid.jsonl').open('w') as out:
        for p,c,j in product((31,61,97),(2.5,3,4),range(3)):
            k = int(c*p+.5)
            seed = 7740000+p*10000+k*10+j
            pts = points(p,k,seed)
            _,pair,r = direct(pts,p)
            h = np.bincount(r.ravel())
            row = dict(p=p,c=c,k=k,seed=seed,**stats(r),pair_peak=int(pair.max()),
                       triple_hist=h.tolist(),log_mgf_pt1=float(logsumexp(.1*np.arange(len(h)),b=h)-3*np.log(p)))
            out.write(json.dumps(row)+'\n')
