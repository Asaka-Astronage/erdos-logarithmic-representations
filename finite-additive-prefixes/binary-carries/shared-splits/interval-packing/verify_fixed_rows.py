"""Rebuild the UNSAT instances for upper endpoints in the powers-of-two row table."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys
from sat_nu import build

def verify(cap,Q,checker):
    T=[1<<j for j in range(Q.bit_length()) if 1<<j<Q]
    N=Q+max(T)
    nv,clauses,_=build(cap,N,Q,T)
    with TemporaryDirectory() as tmp:
        cnf=Path(tmp)/'row.cnf'; proof=Path(tmp)/'row.lrat'
        with cnf.open('w') as out:
            print('p cnf',nv,len(clauses),file=out)
            for c in clauses: print(*c,0,file=out)
        proc=subprocess.run(['cadical','-q','--lrat=true','--binary=false',cnf,proof],stdout=subprocess.DEVNULL)
        assert proc.returncode==20
        test=subprocess.run([checker,cnf,proof],check=True,capture_output=True)
        assert b'c VERIFIED' in test.stdout.splitlines()
        print('cap',cap,'Q',Q,'N',N,'all targets',T,'UNSAT, LRAT VERIFIED',flush=True)
if __name__=='__main__':
    for cap,Q in [(1000,8),(1000,16),(7,32),(6,64)]:
        verify(cap,Q,sys.argv[1] if len(sys.argv)>1 else 'lrat-check')
