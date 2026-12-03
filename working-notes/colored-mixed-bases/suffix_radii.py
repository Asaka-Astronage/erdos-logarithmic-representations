"""Witnesses with increasing isolation radii in the fixed prefix 0..40."""
import json
import subprocess
from collections import Counter
from suffix_audit import E
from sat import validate
from boundary_sat import pin_lower


def main():
    base = json.loads((E/'isolated_2_3_2.json').read_text())
    raw = '\n'.join(' '.join(map(str,[len(base[c]),*base[c]])) for c in 'AB')
    records = []
    for radius in (2,4,8):
        cmd = ['./suffix_check','450','40',str(radius),'0','profile']
        dense = json.loads(subprocess.check_output(cmd,input=raw,text=True))
        assert not dense['clipped']
        T = dense['isolated_T']
        a,b = dense['A'],dense['B']
        validate(a,b,2,3,-1,T,0,'global',True)
        mixed = Counter(x+y for x in a for y in b)
        essential = []
        stages = []
        for x, h in ((T//4,1),(T//2,2),(T,radius)):
            stage = [[v for v in side if T//8<=v<=x and all(u==v or abs(u-v)>h for u in side)]
                     for side in (a,b)]
            stages.append(dict(x=x,H=h,points=stage))
        for points, other in zip(stages[-1]['points'],(b,a),strict=True):
            essential.append({str(v):[v+u for u in other if T//2<=v+u<=T and mixed[v+u]==1]
                              for v in points})
        assert all(len(side)>=2 for side in stages[-1]['points'])
        status = pin_lower(2,3,-1,T,[a,b])['status']
        free = [dense['free_A'],dense['free_B']]
        free_status = pin_lower(2,3,-1,dense['greatest_T'],free)['status'] if radius == 2 else None
        records.append(dict(radius=radius,N=T+2,A=a,B=b,stages=stages,essential=essential,sat=status,
                            free_N=dense['greatest_T']+2,free=free if radius==2 else None,
                            free_sat=free_status))
        print(radius,T+2,[list(map(len,stage['points'])) for stage in stages],flush=True)
    for r in (4,8):
        cmd = ['./suffix_check','450','40',str(r),'0','stages']
        stage = json.loads(subprocess.check_output(cmd,input=raw,text=True))
        assert not stage['clipped']
        if stage['isolated_T']>=0:
            stage['SAT']=pin_lower(2,3,-1,stage['isolated_T'],[stage['A'],stage['B']])['status']
        (E/f'suffix_stages_{r}.json').write_text(json.dumps(stage)+'\n')
    (E/'suffix_radii.json').write_text(json.dumps(records,indent=2)+'\n')


if __name__=='__main__':
    main()
