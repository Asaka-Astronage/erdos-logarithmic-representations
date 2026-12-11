"""Count the coloured fibre in Construction K by testing each pair in F_173."""
from itertools import product

p = 173
target = (171, 139, 54)
coefficients = ((1, 4, 25, 0), (-6, 9, 0, 1), (15, 36, -9, 3))
curves = [[(a*t*t % p, (c*t**3 + d*t*t + e*t) % p) for t in range(p)]
          for a, c, d, e in coefficients]
fibre = []
for t, u in product(range(p), repeat=2):
    w = (target[0] - t - u) % p
    image = tuple((curves[0][t][i] + curves[1][u][i] + curves[2][w][i]) % p
                  for i in range(2))
    if image == target[1:]:
        fibre.append((t, u, w))
assert len(fibre) == p
assert set(fibre) == {(t, (95 + 57*t) % p, (76 - 58*t) % p) for t in range(p)}
print("173 coloured triples on the affine line above (171, 139, 54)")
