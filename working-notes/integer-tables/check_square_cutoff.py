"""Check odd sizes and both parities just beyond the finite cutoff in the repair proof."""
from collections import Counter
import os
import time
from check_small_squares_direct import inspect


def main():
    sizes = list(range(5,49,2)) + list(range(49,55))
    total=Counter()
    for m in sizes:
        stats=Counter()
        groups={}
        failures=[]
        for delta in range(m,m*m-2,m):
            while os.getloadavg()[0] > 18:
                time.sleep(5)
            inspect(m,m,delta,groups,stats,failures)
        assert not failures,failures
        assert stats['addresses']==sum(m*m-2-d for d in range(m,m*m-2,m))
        stats['factor groups']=len(groups)
        total.update(stats)
        print('m',m,dict(stats),flush=True)
    print('Additional sizes',len(sizes),'totals',dict(total),flush=True)


if __name__=='__main__':main()
