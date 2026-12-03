"""Log independent fixed-horizon SAT decisions; UNKNOWN is never an upper bound."""
import json
from sat import solve
from pathlib import Path


def jobs():
    summaries=json.loads(Path('evidence/summary.json').read_text())
    for k in range(1,6):
        for row in json.loads(Path('evidence/calibration.json').read_text()):
            if row['K']==k:
                yield k,(k+1)//2,0,row['last_T'],0,row['mode'],False,4
                yield k,(k+1)//2,0,row['last_T']+1,0,row['mode'],True,4
    for row in summaries:
        k,g,start,t=(row[i] for i in ('K','g','start','T'))
        if start or g>3:
            continue
        ds = [(-1,t)] + [(int(d),z) for d,z in row['jumps'].items()]
        for d,z in ds:
            for delta in (0,1):
                # No equal-size monotonicity assumption is used. Complete trees
                # separately bound all longer horizons.
                yield k,g,d,z+delta,0,'global',d<0 and delta==1,3


if __name__=='__main__':
    path=Path('evidence/sat.jsonl')
    with path.open('w',buffering=1) as f:
        for args in dict.fromkeys(jobs()):
            row=solve(*args)
            f.write(json.dumps(row)+'\n')
