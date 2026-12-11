"""Group matched starts; ratios use both the named and the realized size coefficient."""
import csv
from itertools import groupby
import json
from math import exp
from statistics import mean
from scaling import HERE
from autopsy import uniform_moment

def main():
    data = []
    for name in ('scaling','extended'):
        data.extend(json.loads(s) for s in (HERE/(name+'.jsonl')).read_text().splitlines())
    with (HERE/'scaling_summary.csv').open('w') as out:
        writer = None
        for (p,c,k), group in groupby(data,key=lambda x:(x['p'],x['c'],x['k'])):
            batch = list(group)
            n = p**3
            mu = k**3/n
            for method in ('start','holes','energy'):
                vals = [r[method] for r in batch]
                holes = mean(r['holes'] for r in vals)
                v = mean(r['v_ratio'] for r in vals)
                row = dict(p=p,c=c,k=k,starts=len(vals),method=method,holes_mean=holes,
                           holes_min=min(r['holes'] for r in vals),holes_max=max(r['holes'] for r in vals),
                           avg_h_ratio_nominal=holes/n*exp(c**3/6),
                           avg_h_ratio_realized=holes/n*exp(mu/6),
                           avg_var_over_mu=v,min_var_over_mu=min(r['v_ratio'] for r in vals),
                           max_var_over_mu=max(r['v_ratio'] for r in vals),
                           avg_var_over_random=v*mu*n**2/float((n-1)*uniform_moment(p,k)))
                if writer is None:
                    writer=csv.DictWriter(out,fieldnames=row)
                    writer.writeheader()
                writer.writerow(row)

if __name__=='__main__':
    main()
