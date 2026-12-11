"""Strict hole-improving exchanges, with uniform sampling of tied proposals."""
import json
import numpy as np
from scipy import fft
from scaling import HERE, direct, increment, shifted, energy, stats
from curve_union import search

def main():
    largest = json.loads((HERE/'extended.jsonl').read_text().splitlines()[-1])
    curves = [json.loads(s) for s in (HERE/'curve_union.jsonl').read_text().splitlines()]
    with (HERE/'repair.jsonl').open('w') as out:
        for p in (79,97,127):
            if p == 79:
                pts = np.array(largest['energy']['points'])
                assert largest['p'] == p
            else:
                row = next((r for r in curves if r['p']==p and r['c']==4),None)
                if row is None:
                    row = search(p,4)
                parts = []
                for s,m,u in zip(row['sizes'],row['matrices'],row['translations']):
                    t = np.arange(s)
                    parts.append((np.column_stack((t,t*t,t**3))@np.array(m).T+u)%p)
                pts = np.vstack(parts)
            f,b,r = direct(pts,p)
            rng = np.random.default_rng(7770000+p)
            before = stats(r)
            swaps = []
            holes = before['holes']
            attempts = 0
            for idx in rng.permutation(len(pts))[:64]:
                if holes == 0:
                    break
                attempts += 1
                a = pts[idx].copy()
                f[tuple(a)] = 0
                b -= 2*shifted(f,a)
                b[tuple(2*a%p)] -= 1
                r -= increment(f,b,a)
                freq = fft.rfftn(r==0)*fft.rfftn(b>0).conj()
                gains = np.rint(fft.irfftn(freq,s=f.shape)).astype(np.int32)
                gains[f!=0] = -1
                ties = np.flatnonzero(gains.ravel() == gains.max())
                shortlist = rng.choice(ties,min(len(ties),8),replace=False)
                winner = a
                best = (holes,0)
                for loc in shortlist:
                    v = np.array(np.unravel_index(loc,f.shape))
                    t = r+increment(f,b,v)
                    score = (np.count_nonzero(t==0),energy(t))
                    if score < best:
                        best,winner = score,v
                r += increment(f,b,winner)
                b += 2*shifted(f,winner)
                b[tuple(2*winner %p)] += 1
                f[tuple(winner)] = 1
                holes = int(best[0])
                if np.any(a != winner):
                    swaps.append([a.tolist(),winner.tolist(),holes])
                pts[idx] = winner
            assert int(np.count_nonzero(r == 0)) == holes
            row = dict(p=p,c=4,k=len(pts),start=before,attempts=attempts,swaps=swaps,
                       points=pts.tolist(),pair_peak=int(b.max()),**stats(r))
            out.write(json.dumps(row)+'\n')
            out.flush()
            print(p,before['holes'],len(swaps),holes,flush=True)

if __name__=='__main__':
    main()
