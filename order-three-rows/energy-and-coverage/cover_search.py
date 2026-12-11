"""Coverage-first exchanges with random restarts from Wave 7 hole witnesses."""
from pathlib import Path
import json
import numpy as np
from scipy import fft
from field_search import stats
from verify import recount

HERE=Path(__file__).resolve().parent
SOURCE=HERE.parent/'w7_unrestricted_cover/scaling.jsonl'


def main():
    records=[json.loads(s) for s in SOURCE.read_text().splitlines()]
    with (HERE/'cover_witnesses.jsonl').open('w') as out:
        for p in (17,19,23,29):
            prior=min((r['holes'] for r in records if r['p']==p and r['c']==3),
                      key=lambda r:(r['holes'],r['energy']))
            best=np.array(prior['points'])
            best_h=prior['holes']
            rng=np.random.default_rng(60700+p)
            ix=np.ix_(*([2*np.arange(p)%p]*3))
            cap=2800 if p<=23 else 900
            for it in range(cap):
                if best_h==0:
                    break
                if it%120==0:
                    pts=best.copy()
                    for i in rng.choice(len(pts),2,replace=False):
                        while True:
                            a=rng.integers(p,size=3)
                            if not np.any(np.all(pts==a,axis=1)):
                                pts[i]=a
                                break
                i=rng.integers(len(pts))
                keep=np.delete(pts,i,axis=0)
                f=np.zeros((p,)*3,dtype=int)
                f[tuple(keep.T)]=1
                F=fft.rfftn(f)
                pair=np.rint(fft.irfftn(F**2,s=f.shape)).astype(int)>0
                holes=np.rint(fft.irfftn(F**3,s=f.shape))==0
                hh=np.argwhere(holes)
                H=fft.rfftn(holes)
                gain=fft.irfftn(H*fft.rfftn(pair).conj(),s=f.shape)
                gain+=fft.irfftn(H*F.conj(),s=f.shape)[ix]
                gain=np.rint(gain).astype(int)
                gain+=holes[np.ix_(*([3*np.arange(p)%p]*3))]
                gain[f!=0]=-1
                # This sum overestimates the union gain if two types repair one hole.
                # Random order within ties allows neutral moves.
                prev=len(hh)+1
                chosen=None
                for loc in np.argsort(-(gain+rng.random(f.shape)*0.01).ravel())[:24]:
                    x=np.array(np.unravel_index(loc,f.shape))
                    miss=~pair[tuple(((hh-x)%p).T)] & ~f[tuple(((hh-2*x)%p).T)].astype(bool)
                    n=int(np.count_nonzero(miss & np.any(hh!=3*x%p,axis=1)))
                    if n<prev:
                        prev,chosen=n,x
                a=pts[i]
                old=int(np.count_nonzero(~pair[tuple(((hh-a)%p).T)] &
                          ~f[tuple(((hh-2*a)%p).T)].astype(bool) & np.any(hh!=3*a%p,axis=1)))
                if prev<=old:
                    pts[i]=chosen
                    if prev<best_h:
                        best_h=prev
                        best=pts.copy()
            s=stats(best,p)
            assert best_h==s['holes']
            r,_=recount(best,p)
            assert (r==0).sum()==best_h and r@r==s['energy']
            rec=dict(p=p,start=prior['holes'],attempts=it if best_h==0 else cap,
                     **s,points=best.tolist())
            out.write(json.dumps(rec)+'\n')
            out.flush()
            print(p,rec['start'],best_h,s['variance'],s['peak'],rec['attempts'],flush=True)


if __name__=='__main__':
    main()
