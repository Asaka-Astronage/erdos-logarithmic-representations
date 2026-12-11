"""Grow each finite witness by coverage-first point insertion."""
import json
from pathlib import Path
import numpy as np
from scipy import fft
from field_search import counts, stats
from verify import recount

ROOT=Path(__file__).resolve().parent


def main():
    starts={}
    for line in (ROOT/'field_witnesses.jsonl').read_text().splitlines():
        row=json.loads(line)
        starts[row['p']]=min((row[m] for m in ('energy','two')),key=lambda s:s['holes'])
    for line in (ROOT/'cover_witnesses.jsonl').read_text().splitlines():
        row=json.loads(line)
        starts[row['p']]=row
    with (ROOT/'grown_witnesses.jsonl').open('w') as out:
        for p,initial in sorted(starts.items()):
            pts=np.array(initial['points'])
            path=[]
            ix=np.ix_(*([2*np.arange(p)%p]*3))
            while True:
                f,_,_,r=counts(pts,p)
                holes=(r==0)
                if not holes.any():
                    break
                F=fft.rfftn(f)
                pair=np.rint(fft.irfftn(F**2,s=f.shape))>0
                hh=np.argwhere(holes)
                H=fft.rfftn(holes)
                gain=np.rint(fft.irfftn(H*fft.rfftn(pair).conj(),s=f.shape)
                           +fft.irfftn(H*F.conj(),s=f.shape)[ix]).astype(int)
                gain+=holes[np.ix_(*([3*np.arange(p)%p]*3))]
                gain[f!=0]=-1
                locs=np.argsort(-gain.ravel(),kind='stable')[:12]
                best=-1
                for loc in locs:
                    x=np.array(np.unravel_index(loc,f.shape))
                    fixed=pair[tuple(((hh-x)%p).T)] | f[tuple(((hh-2*x)%p).T)].astype(bool) | np.all(hh==3*x%p,axis=1)
                    if fixed.sum()>best:
                        best=int(fixed.sum())
                        take=x.copy()
                assert best>0
                path.append([len(hh),best])
                pts=np.vstack([pts,take])
            rr,_=recount(pts,p)
            assert rr.min()>0
            s=stats(pts,p)
            assert rr@rr==s['energy']
            rec=dict(p=p,k=len(pts),path=path,**s,points=pts.tolist())
            out.write(json.dumps(rec)+'\n')
            out.flush()
            print(p,len(pts),len(path),round(s['variance'],5),round(6*(len(pts)/p)**3,5),
                  s['peak'],s['actual_two_hits'],flush=True)


if __name__=='__main__':
    main()
