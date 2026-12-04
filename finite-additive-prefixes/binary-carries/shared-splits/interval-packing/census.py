"""Exact maxima over all global-cap prefixes for K <= 5. Python integers encode the cuts."""
from functools import lru_cache

def mask(points, Q, t):
    out=0
    for x in points:
        if Q+t-x in points:
            lo,hi=max(0,x-t),min(Q,x)
            if lo<=hi:
                out |= ((1<<(hi-lo+1))-1)<<lo
    return out

def packing(rows):
    def best(i,used):
        if i==len(rows): return 0
        skip=best(i+1,used)
        if used&rows[i] or not rows[i]: return skip
        return max(skip,1+best(i+1,used|rows[i]))
    return best(0,0)

def census(K, bound):
    points={0}; counts=[1]+[0]*(2*(bound+1))
    longest={}; one_row={}; total=0
    def walk(i, inherited):
        nonlocal total
        if i>bound+1: raise AssertionError("endpoint bound too small")
        def visit():
            nonlocal total
            total+=1
            current=inherited
            # Only rows acquiring a new power target at this endpoint can improve.
            for j in range(i.bit_length()):
                t=1<<j; Q=i-t
                if t>=Q: break
                val=packing([mask(points,Q,1<<h) for h in range(j+1)])
                current=max(current,val)
                if Q in (8,16,32,64,128):
                    one_row[Q]=max(one_row.get(Q,0),val)
            for m in range(1,current+1): longest[m]=max(longest.get(m,0),i)
            walk(i+1,current)
        if counts[i]: visit()
        if counts[2*i]>=K or any(counts[i+a]+2>K for a in points): return
        for a in points: counts[i+a]+=2
        counts[2*i]+=1; points.add(i)
        visit()
        points.remove(i); counts[2*i]-=1
        for a in points: counts[i+a]-=2
    walk(1,0)
    return longest,one_row,total
if __name__=='__main__':
    for K,ends in [(2,[4]),(3,[10,10]),(4,[45,45,45]),(5,[59,59,59,52])]:
        got,fixed,total=census(K,ends[0])
        assert got==dict(enumerate(ends,1))
        print(K,got,'fixed rows',fixed,'prefix nodes',total,flush=True)
