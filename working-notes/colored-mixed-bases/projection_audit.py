"""Truth tables of the SAT encoding, including free horizons and relaxed ranks."""
import itertools
import json
from pathlib import Path
import subprocess
import tempfile
from sat import encode


def main():
    instances = assignments = satisfiable = 0
    modes = ('global','local','distinct')
    with tempfile.TemporaryDirectory(dir='.') as folder:
        path = Path(folder)/'instance.cnf'
        for T in range(4):
            for start,k,g,d,mode,relaxed in itertools.product(
                    sorted({0,T//2,T}), (1,2,3), (1,2), (-1,0,1,2), modes, (False,True)):
                horizons = [None]
                if mode=='global' and not relaxed and start<T:
                    horizons.extend(sorted({start,T-1}))
                for minimum in horizons:
                    form, a, b = encode(k,g,d,T,start,mode,relaxed,minimum)
                    assert a+b==list(range(1,len(a+b)+1))
                    form.write(path)
                    cmd=['./projection_audit',path,T,start,k,g,d,modes.index(mode),int(relaxed),
                         -1 if minimum is None else minimum]
                    result = subprocess.check_output(list(map(str,cmd)),text=True).strip().split()
                    n,s = map(int,result)
                    assignments+=n
                    satisfiable+=s
                    instances+=1
    data = dict(instances=instances, assignments=assignments, satisfiable=satisfiable,
                T=list(range(4)), K=[1,2,3], g=[1,2], d=[-1,0,1,2])
    print(json.dumps(data))
    Path('evidence/projection.json').write_text(json.dumps(data,indent=2)+'\n')


if __name__=='__main__':
    main()
