"""Check the four-face encoding by generating actual hyperedges over small fields."""
from collections import Counter
from itertools import combinations, product
from integer_model import BinaryField


def run(q, matching_size):
    if q == 8:
        field = BinaryField(3)
        def add(x,y):
            return x ^ y
        sub = add
        def mul(x,y):
            if not x or not y:
                return 0
            return field.powers[(field.logs[x]+field.logs[y]) % (q-1)]
    else:
        def add(x,y):
            return (x+y) % q
        def sub(x,y):
            return (x-y) % q
        def mul(x,y):
            return x*y % q
    inverse = {x:next(y for y in range(1,q) if mul(x,y)==1) for x in range(1,q)}
    def div(x,y):
        return mul(x,inverse[y])

    rows = [(x,y,add(x,y),div(y,x)) for x,y in product(range(1,q),repeat=2) if add(x,y)]
    # Pack faces in separate parts. Distinct (u,v,w,scale) have different bits.
    universe = list(product(range(q),range(q),range(q),range(1,q)))
    masks = [[0]*q for _ in range(4)]
    for index,(u,v,w,scale) in enumerate(universe):
        if len({u,v,w})<3:
            continue
        face_labels = (div(sub(v,u),scale), div(sub(w,v),scale),
                       div(sub(w,u),scale), div(sub(w,v),sub(v,u)))
        for part,label in enumerate(face_labels):
            masks[part][label] |= 1 << index

    seen = []
    for x,y,z,r in rows:
        faces = [set() for _ in range(4)]
        for u,scale in product(range(q),range(1,q)):
            v = add(u,mul(scale,x))
            w = add(v,mul(scale,y))
            tet = (u,v,w,scale)
            for i,missing in enumerate((2,0,1,3)):
                face = tet[:missing]+tet[missing+1:]
                assert face not in faces[i]
                faces[i].add(face)
        seen.append(faces)

    for a,b in combinations(range(len(rows)),2):
        for i in range(4):
            assert bool(seen[a][i] & seen[b][i]) == (rows[a][i] == rows[b][i])

    histogram = Counter()
    for witnesses in combinations(rows,matching_size):
        cols = tuple(set(col) for col in zip(*witnesses))
        if min(map(len,cols))<matching_size:
            continue
        count = sum(all(s in col for s,col in zip(row,cols)) for row in rows)
        valid = (1 << len(universe))-1
        for i,col in enumerate(cols):
            valid &= sum(masks[i][s] for s in col)
        assert valid.bit_count() == q*(q-1)*count
        histogram[count] += 1
    print(f'field={q} witnesses={matching_size} matchings={sum(histogram.values())} '
          f'solutions_histogram={sorted(histogram.items())} lifts_per_solution={q*(q-1)}')


if __name__ == '__main__':
    for q in (7,8,11):
        run(q,3)
        if q <= 8:
            run(q,4)
