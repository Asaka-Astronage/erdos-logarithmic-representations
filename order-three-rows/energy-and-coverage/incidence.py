"""Exact pair and plane maxima, and masses at all five surviving pairs of levels."""
import csv
import json
from itertools import product
from pathlib import Path
import numpy as np
from verify import recount

root=Path(__file__).resolve().parent


def caps(pts,p):
    sums=(pts[:,None,:]+pts[None,:,:])%p
    ids=sums[:,:,0]*p*p+sums[:,:,1]*p+sums[:,:,2]
    pair=int(np.bincount(ids.ravel()).max())
    normals=[(1,a,b) for a,b in product(range(p),repeat=2)]
    normals += [(0,1,b) for b in range(p)]+[(0,0,1)]
    plane=0
    for i in range(0,len(normals),128):
        h=np.array(normals[i:i+128])@pts.T%p
        for row in h:
            plane=max(plane,int(np.bincount(row).max()))
    return pair,plane


def main():
    sources=[('rounded_witnesses.jsonl',['best']),('field_witnesses.jsonl',['two','energy']),
             ('grown_witnesses.jsonl',['']),('cover_witnesses.jsonl',[''])]
    if (root/'weighted_repair.json').exists():
        sources.append(('weighted_repair.json',['']))
    atoms=[(12,36),(18,42),(24,66),(24,72),(24,78)]
    with (root/'incidence.csv').open('w') as out:
        writer=csv.writer(out)
        writer.writerow(['file','objective','p','k','holes','pair','plane','triple','levels',*[f'{a}/{b}' for a,b in atoms]])
        for fname,modes in sources:
            for row in map(json.loads,(root/fname).read_text().splitlines()):
                p=row['p']
                for mode in modes:
                    s=row[mode] if mode else row
                    pts=np.array(s['points'])
                    r,_=recount(pts,p)
                    pair,plane=caps(pts,p)
                    assert r@r==s['energy'] and (r==0).sum()==s['holes'] and r.max()==s['peak']
                    writer.writerow([fname,mode,p,len(pts),s['holes'],pair,plane,r.max(),len(np.unique(r)),
                                     *[int(np.isin(r,[a,b]).sum()) for a,b in atoms]])
    print('wrote incidence.csv')


if __name__=='__main__':
    main()
