"""Compare both versions of the diagonal tree with the existing finite ET extrema."""
import json
import subprocess
from pathlib import Path
previous = Path('../20261128-1724_etfinite/results.json')
records = json.loads(previous.read_text())
rows = []
for reference in records['small_exact']:
    k, mode, target = (reference[key] for key in ('k', 'mode', 'best_N'))
    trial = json.loads(subprocess.check_output(['./tree', str(k), str((k + 1)//2), '0',
                                                str(target + 1), mode]))
    assert trial['best_T'] == target and trial['levels'][-1] == 0
    strip = {tuple(i for i in a if i <= target) for a, b in trial['examples'] if a == b}
    assert strip == {tuple(a) for a in reference['sets']}
    rows.append(dict(K=k, mode=mode, last_T=target, extrema=len(strip)))
Path('evidence/calibration.json').write_text(json.dumps(rows,indent=2)+'\n')
print(rows)

# Baseline k=6: verify all 116 local witnesses, and all archived global maximal witnesses.
# The two k=6 upper bounds are inherited using diagonal equivalence.
from sat import validate
local=next(r for r in records['k6_local_sharded'] if r['status']=='exhausted')
archive=records['k6_global_exact']
for trial in (local,archive):
    for a in trial['sets']:
        validate(a,a,6,3,0,trial['best_N'],0,trial['mode'],False)
print("k=6 stored witnesses:",local['best_N'],len(local['sets']),archive['best_N'],len(archive['sets']))
