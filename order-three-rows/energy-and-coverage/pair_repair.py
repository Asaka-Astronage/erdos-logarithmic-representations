"""Run the two-point search from the 23-field cover witness and certify its output."""
import json
from pathlib import Path
import subprocess
import tempfile
import numpy as np
from field_search import stats
from verify import recount

root=Path(__file__).resolve().parent
p=23
row=next(r for r in map(json.loads,(root/'cover_witnesses.jsonl').read_text().splitlines()) if r['p']==p)
points=np.array(row['points'])
ids=np.ravel_multi_index(points.T,(p,)*3)
with tempfile.TemporaryDirectory(dir=root) as dest:
    exe=Path(dest)/'exchange'
    subprocess.run(['c++','-O3','-std=c++17',str(root/'two_exchange.cpp'),'-o',str(exe)],check=True)
    res=subprocess.run([str(exe)],text=True,input=' '.join(map(str,[p,400,*ids])),
                       stdout=subprocess.PIPE,check=True)
holes,*ids=map(int,res.stdout.split())
pts=np.array(np.unravel_index(ids,(p,)*3)).T
r,_=recount(pts,p)
assert (r==0).sum()==holes
record=dict(p=p,**stats(pts,p),points=pts.tolist())
(root/'pair_repair.json').write_text(json.dumps(record)+'\n')
print(p,holes,record['variance'],record['peak'],flush=True)
