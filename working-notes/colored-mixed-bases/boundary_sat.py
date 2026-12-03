"""Certify large boundaries by SAT after an exhaustive membership-prefix split."""
import argparse
import json
import subprocess
import tempfile
from pathlib import Path
from sat import encode, validate

E=Path('evidence')


def run_tree(k,g,d,horizon):
    if horizon==0:
        # Only used with start=0 and positive caps.
        return [[[0],[0]]]
    cmd=['./tree',k,g,d,horizon,'global',0,'frontier']
    data=json.loads(subprocess.check_output(list(map(str,cmd))))
    assert len(data['frontier'])==data['levels'][-1]
    return data['frontier']


def solve_cnf(formula):
    with tempfile.TemporaryDirectory(dir='.') as tmp:
        path=Path(tmp)/'query.cnf'
        formula.write(path)
        proc=subprocess.run(['cadical','-q','-n','-t','45',str(path)],capture_output=True,text=True)
    return {10:'SAT',20:'UNSAT',0:'UNKNOWN'}[proc.returncode]

def pin_lower(k,g,d,T,witness):
    validate(*witness,k,g,d,T,0,'global',False)
    f,A,B=encode(k,g,d,T,0,'global',False)
    for side,vals in ((A,set(witness[0])),(B,set(witness[1]))):
        for i,var in enumerate(side):
            f.add(var if i in vals else -var)
    status=solve_cnf(f)
    assert status=='SAT'
    return dict(K=k,g=g,d=d,T=T,status=status,A=witness[0],B=witness[1],
                variables=f.variables,clauses=len(f.clauses))


def run_case(k,g,d,T,H,relaxed,witness=None,lower_d=None):
    # Any original solution has a coloring with its first unequal point in A.
    cover=run_tree(k,g,d,T)
    hi=H+1 if relaxed else H
    lo=None if relaxed else T+1
    f,A,B=encode(k,g,d,hi,0,'global',relaxed,minimum=lo)
    choices=[]
    for left,right in cover:
        v=f.var()
        choices.append(v)
        for side,vals in ((A,set(left)),(B,set(right))):
            for i in range(T+1):
                f.add(-v,side[i] if i in vals else -side[i])
    f.add(*choices)
    upper=solve_cnf(f)
    assert upper=='UNSAT',(k,g,d,T,H,relaxed,upper)
    lower_d=d if lower_d is None else lower_d
    # A complete SAT instance at the exact lower endpoint. Pinning its
    # mathematical witness leaves all Tseitin/cardinality variables unconstrained.
    if witness is None:
        at=json.loads(subprocess.check_output(list(map(str, ['./tree',k,g,lower_d,T+1,'global']))))
        assert at['best_T']==T
        witness=at['examples'][0]
    lower=pin_lower(k,g,lower_d,T,witness)['status']
    return dict(K=k,g=g,d=lower_d,upper_d=d,last_T=T,upper_H=H,relaxed=relaxed,parents=cover,
                upper=upper,lower=lower,A=witness[0],B=witness[1])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--extra',action='store_true')
    p.add_argument('--four', action='store_true', help='pin the cross-cap-four endpoint at rank width one')
    p.add_argument('--free',action='store_true',help='pin the unranked constructive lower bounds')
    args=p.parse_args()
    if args.four:
        w=json.loads((E/'pairrank_4_2_1.json').read_text())
        result=pin_lower(4,2,1,w['best_T'],[w['A'],w['B']])
        (E/'lower_4_2_1.json').write_text(json.dumps(result)+'\n')
        return
    if args.free:
        records=[]
        for k,g in ((2,3),(3,2)):
            for label in ('free','refined'):
                row=json.loads((E/f'lower_{label}_{k}_{g}.json').read_text())
                result=pin_lower(k,g,-1,row['N']-2,[row['A'],row['B']])
                records.append(dict(case=label,**result))
        (E/'free_witness_SAT.jsonl').write_text(''.join(json.dumps(r)+'\n' for r in records))
        return
    path=E/('boundary_extra.jsonl' if args.extra else 'boundary_sat.jsonl')
    with path.open('w',buffering=1) as f:
        if args.extra:
            for d in (1,2,3):
                source=E/f'rank_3_2_{d}.json'
                if not source.exists() or not source.stat().st_size:
                    continue
                data=json.loads(source.read_text())
                T=data['best_T']
                H=next(i for i,v in enumerate(data['levels']) if not v)-1
                assert T==H
                row=run_case(3,2,d,T,H,True,data['examples'][0])
                f.write(json.dumps(row)+'\n')
            r=json.loads((E/'pairrank_3_2_3.json').read_text())
            row=pin_lower(3,2,3,r['best_T'],[r['A'],r['B']])
            (E/'lower_3_2_3.json').write_text(json.dumps(row)+'\n')
            return
        all_rows=json.loads((E/'summary.json').read_text())
        for row in all_rows:
            k,g,H=row['K'],row['g'],row['T']
            if row['start']:
                continue
            w=json.loads((E/f'main_{k}_{g}.json').read_text())['examples'][0]
            f.write(json.dumps(run_case(k,g,-1,H,H,True,w))+'\n')
            # In each ranked row one interval SAT query covers EVERY T beyond
            # the reported bound through H. Larger T is excluded above.
            jumps=[(int(d),t) for d,t in row['jumps'].items()]
            for i,(dd,T) in enumerate(jumps):
                if T<H:
                    end_d=jumps[i+1][0]-1 if i+1<len(jumps) else H+1
                    f.write(json.dumps(run_case(k,g,end_d,T,H,False,lower_d=dd))+'\n')


if __name__=='__main__':
    main()
