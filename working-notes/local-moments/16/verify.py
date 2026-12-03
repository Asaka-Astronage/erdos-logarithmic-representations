"""End-to-end integer checks, including both original Farkas cores and their controls."""
from collections import Counter
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
import json
from check_start4 import verify as infinite
from check_blocks import check as finite

HERE=Path(__file__).resolve().parent
R2=HERE.parent/'02'
def old_module(folder):
    spec=spec_from_file_location('prior_verify',HERE.parent/folder/'verify.py')
    module=module_from_spec(spec);spec.loader.exec_module(module)
    return module

def lower_boundary():
    doc=json.loads((R2/'priced_3_3_15.json').read_text())
    assert (doc['K'],doc['M'],doc['N'])==(3,3,15)
    co=Counter();accepted=0
    for key,terms in doc['dual'].items():
        n=int(key)
        weights=[]
        for c,v in terms:
            assert type(v) is int and (not c or all(1<=i<=n for i in c))
            co[tuple(c)]+=v
            weights.append((sum(1<<i for i in c),v))
        for mask in range(1,1<<(n+1),2):
            r=sum(((mask>>i)&1)*((mask>>(n-i))&1) for i in range(n+1))
            if int(n>=3)<=r<=3:
                assert sum(v for m,v in weights if m&mask==m)>=0
                accepted+=1
    constant=co.pop(())
    assert not any(co.values()) and constant<0
    print('K3 M3 N15: integer constant',constant,'on',accepted,'permitted row/atom pairs.')

def integer_end(k,m):
    sets=[(0,)]
    for n in range(1,100):
        nxt=[]
        for a in sets:
            for b in [a,a+(n,)]:
                r=sum(n-i in b for i in b)
                if int(n>=m)<=r<=k:nxt.append(b)
        if not nxt:return n-1,len(sets),sets[0]
        sets=nxt
    raise RuntimeError('unexpected depth')

def main():
    infinite()
    assert finite(HERE/'k4_80.json.gz')==([],[])
    lower_boundary()
    for k,m,end in [(2,2,9),(3,1,12),(3,3,14),(3,4,15),(4,1,55)]:
        v,num,one=integer_end(k,m);assert v==end
        print('Integer positive control',k,m,'last',v,'sets',num,'example',one)
    r14=old_module('14')
    r14.verify_old(2,2);r14.verify_old(3,1);r14.verify_cyclic14()
    r9=old_module('09');r9.check_positive(17)
if __name__=='__main__':main()
