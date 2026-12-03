"""Generate support by extending in descending order. Each pair removes its possible third points."""
def enumerate_shapes(m,limit):
    inv2=pow(2,-1,m)
    # Pair conflicts already involving the root, and newly formed triples.
    remove=[[0]*m for _ in range(m)]
    for a in range(1,m):
        for b in range(1,a):
            banned={(a+b)%m,(a-b)%m,(b-a)%m,(a+b)*inv2%m,(2*a-b)%m,(2*b-a)%m}
            remove[a][b]=sum(1<<x for x in banned)
    root_adj=[sum(1<<x for x in {(-b)%m,2*b%m,inv2*b%m}) for b in range(m)]
    def extend(a,pool):
        yield a
        if len(a)==limit:return
        while pool:
            b=pool.bit_length()-1
            pool^=1<<b
            remaining=pool&~root_adj[b]
            for i in a[1:]:
                remaining&=~remove[i][b]
            yield from extend(a+(b,),remaining)
    return extend((0,),(1<<m)-2)
