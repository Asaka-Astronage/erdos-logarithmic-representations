"""Larger-prime continuation, one paired start per size."""
from scaling import HERE, search, stats, direct
import numpy as np
import json

def main():
    with (HERE/'extended.jsonl').open('w') as out:
        for p, c in [(41,2.5),(41,3),(41,4),(53,4),(61,2.5),(61,3),(61,4),(79,4)]:
            k = int(c*p+.5)
            rng = np.random.default_rng(7700000 + 10000*p + 10*k)
            start = np.column_stack(np.unravel_index(rng.choice(p**3,k,replace=False),(p,)*3))
            orders = [rng.permutation(k) for _ in range(2)]
            row = dict(p=p,c=c,k=k,seed=0,start=stats(direct(start,p)[2]))
            for method in ('energy','holes'):
                row[method] = search(start,p,orders,method)
            out.write(json.dumps(row)+'\n')
            out.flush()
            print('verified',p,c,flush=True)

if __name__ == '__main__':
    main()
