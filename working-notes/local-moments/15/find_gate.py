"""Find a small collection whose coverage alone excludes every even point."""
from check_endpoint import cells
from itertools import combinations_with_replacement
def find(start,end):
    targets=set(range(start,end+1))
    bad=[]
    for A in cells(end):
        if not any(i and i%2==0 for i in A): continue
        missing=targets-{a+b for a,b in combinations_with_replacement(A,2)}
        if not missing:return None
        bad.append(missing)
    chosen=[end]
    remaining=[v for v in bad if end not in v]
    while remaining:
        s=max(sorted(targets),key=lambda s: sum(s in v for v in remaining))
        chosen.append(s)
        remaining=[v for v in remaining if s not in v]
    for s in list(chosen[1:]):
        trial=set(chosen)-{s}
        if all(v&trial for v in bad):chosen.remove(s)
    return sorted(chosen)
if __name__=='__main__':
    for M in (20,30,42,59):
        for U in range((3*M+1)//2,2*M-2):
            v=find(M,U)
            if v:
                print(M,U,v,flush=True)
                break
