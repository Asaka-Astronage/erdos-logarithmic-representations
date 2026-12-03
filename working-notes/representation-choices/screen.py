"""Size-matched comparisons. The rows are dependent witnesses, not a statistical sample."""
import csv
import json
import math
from statistics import median
from families import DATA
import numpy as np


def main():
    with (DATA/'metrics.csv').open() as f:
        rows={r['id']:r for r in csv.DictReader(f)}
    exact={(r['id'],r['side']):r for r in map(json.loads,(DATA/'sidon.jsonl').read_text().splitlines())}
    prof=np.load(DATA/'profiles.npz')
    for key,r in rows.items():
        profile=prof[key+'__reach']
        n=int(r['N'])
        cyclic=r['family'].startswith('b-')
        r['sidon_fraction_lb']=exact[key,'A']['lower']/int(r['A_size'])
        r['branch_mid_scaled']=float(r['branch2'])/math.sqrt(n+1)
        r['peakgap_scaled']=float(r['peak_gap'])/(n+1) if r['peak_gap'] else ''
        r['carry_per_bit']=float(r['carry_mean'])/n.bit_length()
        r['maxgap_scaled']=float(r['A_gapmax'])/math.sqrt(n+1)
        r['reach_edge_bulk']=float(r['reach_dilated'])-float(r['reach_bulk'])
        q=max(2,n//max(1,math.isqrt(int(math.log(n+1)))))
        r['reach_slow']=float(profile.mean() if cyclic else profile[:n//q+1].mean())
    fields=['peak','mean2','peakgap_scaled','short_frac','maxgap_scaled','A_corr1','A_corr2',
            'A_bias2','A_bias3','branch_mid_scaled','carry_per_bit','carry_zero','A_root2',
            'A_root3','A_root4','A_root5','A_root8','A_sidon_first18','sidon_fraction_lb',
            'reach0','reach_chart','reach_dilated','reach_edge_bulk','reach_slow','back_per_step']
    ns=[31,63,127,255,511,1023]
    def val(r,k):
        return None if r[k]=='' else float(r[k])
    def score(x,y,k):
        a,b=val(x,k),val(y,k)
        if a is None or b is None:
            return None
        return (int(a>b)+.5*int(a==b))
    def stats(pairs,k):
        scores=[score(x,y,k) for x,y in pairs]
        scores=[v for v in scores if v is not None]
        return (sum(scores)/len(scores) if scores else None),len(scores)
    pairs=[]
    folded=[]
    small=[]
    exactpeak=[]
    for n in ns:
        for i in [19,73]:
            a=rows[f'anneal{n}-{i}']
            folded.append((a,rows[f'fold{n+1}']))
            for j in [19,73]:
                c=rows[f'circle{n+1}-{j}']
                pairs.append((a,c))
                diff=abs(int(a['global_peak'])-int(c['global_peak']))
                if diff<=2:
                    small.append((a,c))
                if not diff:
                    exactpeak.append((a,c))
    exactpeak=[(r,rows['circle'+str(int(r['N'])+1)+'-'+key.split('-')[-1]])
               for key,r in rows.items() if r['family']=='a-capmatch']
    assert all(a['global_peak']==b['global_peak'] for a,b in exactpeak)
    with (DATA/'screen.csv').open('w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['quantity','A_gt_B','pairs','A_gt_B_capdiff_le2','cap_pairs','A_gt_B_cap_equal',
                      'equal_pairs','A_gt_fold','fold_pairs','fixed_increases','fixed_steps',
                      'curve11','curve149','pair_L6','pair_L14','thin_L6','thin_L14'])
        for k in fields:
            fixed=[val(rows[f'fixed{n}'],k) for n in ns]
            steps=[b>a for a,b in zip(fixed,fixed[1:]) if a is not None and b is not None]
            out.writerow([k,*stats(pairs,k),*stats(small,k),*stats(exactpeak,k),*stats(folded,k),
                          sum(steps),len(steps),*[val(rows[x],k) for x in
                          ['curve11','curve149','pair2-01-6','pair2-01-14','thin2-01-6','thin2-01-14']]])
    with (DATA/'scales.csv').open('w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['id','N','start_B','horizon','chart','intrinsic','log_prediction','bulk'])
        for key,r in rows.items():
            n=int(r['N']); h=n//2
            profile=prof[key+'__reach']
            for q in sorted(set([2,4,8,max(2,math.isqrt(n+1)),max(2,n//3)])):
                b=n//q
                if b<1:
                    continue
                chart=float(profile[:b+1].mean())
                out.writerow([key,n,b,h,chart,float(profile.mean()) if r['family'].startswith('b-') else chart,
                              math.log(h/b),r['reach_bulk']])
    print(f'{len(fields)} quantities; {len(pairs)} matched pairs; {len(small)} close caps; {len(exactpeak)} equal caps')


if __name__=='__main__':
    main()
