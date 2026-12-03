"""The common two-colouring is essential in the finite minimum at p=13."""
from collections import Counter

p = 13
m = p * (p - 1)
g = 2
digits = {i + (p-1)*((i-pow(g, i, p)) % p) for i in range(p-1)}
two_colour = digits | {(x + 52) % m for x in digits}
holes = set(range(m)) - {(a+b) % m for a in two_colour for b in two_colour}
assert holes == {13, 39, 65, 91, 117, 143}
independent = digits | {(x + 1) % m for x in digits} | {-x % m for x in digits}
counts = Counter((a+b) % m for a in independent for b in independent)
assert len(counts) == m and max(counts.values()) == 22
print("two-colour witness holes", sorted(holes))
print("independent layers: residues covered, peak", len(counts), max(counts.values()))
