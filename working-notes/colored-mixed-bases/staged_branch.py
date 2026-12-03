"""Reopen prefixes of an exact d=9 extremum that already has isolated points on three scales."""
import json
import subprocess
from suffix_audit import E
from sat import validate
from boundary_sat import pin_lower


def stage_counts(a,b,T):
    return [[sum(max(1,x//8)<=v<=x and all(v==u or abs(v-u)>h for u in side) for v in side)
             for side in (a,b)] for x,h in ((T//4,1),(T//2,2),(T,4))]


def main():
    extrema=json.loads((E/'rank_2_3_9.json').read_text())
    T=extrema['best_T']
    a,b=next((a,b) for a,b in extrema['examples'] if a[:5]==[0,1,2,15,19]
             and b[:5]==[0,3,6,9,12] and min(v for stage in stage_counts(a,b,T) for v in stage)>=2)
    raw='\n'.join(' '.join(map(str,[len(w),*w])) for w in (a,b))
    records=[]
    for prefix in (40,30,20):
        cmd=['./suffix_check','480',str(prefix),'4','0','stages','160000000']
        result=json.loads(subprocess.check_output(cmd,input=raw,text=True))
        t=result['isolated_T']
        assert t>=0 or result['stopped']
        if t>=0:
            validate(result['A'],result['B'],2,3,-1,t,0,'global',True)
            stages=stage_counts(result['A'],result['B'],t)
            assert all(min(stage)>=2 for stage in stages)
            result['stages']=stages
            result['sat']=pin_lower(2,3,-1,t,[result['A'],result['B']])['status']
        free=pin_lower(2,3,-1,result['greatest_T'],[result['free_A'],result['free_B']])
        result['free_sat']=free['status']
        records.append(dict(prefix=prefix,**result))
        print(prefix,t+2 if t>=0 else None,result['greatest_T']+2,result['nodes'],result['stopped'],flush=True)
        (E/'staged_branch.json').write_text(json.dumps(dict(seed=[a,b],seed_T=T,stages=stage_counts(a,b,T),
                                                           records=records),indent=2)+'\n')


if __name__=='__main__':
    main()
