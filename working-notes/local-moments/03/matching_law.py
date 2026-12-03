"""Exact finite local laws. Coordinates are their actual positive integer labels."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import comb


def central(k):
    return F(comb(2*k, k), 4**k) if k >= 0 else F(0)


def profile(n):
    normal = sum(central(j) for j in range(9))
    values = []
    for i in range(n + 1):
        k = i // 2
        odd = sum((central(j-1)*central(k-j) for j in range(1, min(9, k)+1)), F(0)) / normal
        values.append(odd if i % 2 else central(k) - central(k-1)/2 + odd/2)
    return values


@dataclass
class Branch:
    weight: F
    fixed: dict
    edges: list  # (left, right, conditional probability of winning)


def integer_law(n):
    p = profile(n)
    pairs = [(i, n-i) for i in range(1, (n+1)//2)]
    total = sum((p[i]*p[j] for i, j in pairs), F(0))
    branches = []
    for a in range(2):
        for b in range(1 if n % 2 else 2):
            mass = p[n] if a else 1-p[n]
            fixed = {n: a}
            if n % 2 == 0:
                fixed[n//2] = b
                mass *= p[n//2] if b else 1-p[n//2]
            if not mass:
                continue
            budget = F(0)
            if not a:
                if n < 37:
                    budget = total/(1-p[n])
                else:
                    budget = 1 - (p[n//2]/(2*(1-p[n])) if b else F(0))
            edges = [(i, j, budget*p[i]*p[j]/total if total else F(0)) for i, j in pairs]
            branches.append(Branch(mass, fixed, edges))
    return p, branches


def cyclic_law(t, n):
    """Even m with rational p=1/t. The proof covers all even m>=18."""
    m = 2*(t*t-t+1)
    p = F(1, t)
    pairs = []
    diagonal = []
    for i in range(1, m):
        j = (n-i) % m
        if i < j:
            pairs.append((i, j))
        if i == j:
            diagonal.append(i)
    branches = []
    labels = ([n] if n else []) + diagonal
    for bits in product(range(2), repeat=len(labels)):
        fixed = dict(zip(labels, bits))
        if len(bits) == 3:
            # Pairwise independent, with no triple intersection.
            weight = [1-3*p+3*p*p, p-2*p*p, p*p, F(0)][sum(bits)]
        else:
            weight = p**sum(bits) * (1-p)**(len(bits)-sum(bits))
        if not weight:
            continue
        active = not fixed.get(n, 0) and sum(fixed[i] for i in diagonal) + (n == 0) < 2
        q = F(int(active), len(pairs))
        branches.append(Branch(weight, fixed, [(i, j, q) for i, j in pairs]))
    return [F(1)] + [p]*(m-1), branches


def affine_law(p, branch):
    """Return sign biases and the affine nonwinning endpoint probabilities.

    A random sign of mean a is represented by its centered value sign-a.
    All these centered variables are independent.
    """
    weights = sorted({q for _, _, q in branch.edges if q})
    nodes = [q/(1-q) for q in weights]
    coeff = {}
    for q, t in zip(weights, nodes):
        row = []
        residual = F(1)
        for a in nodes:
            row.append(residual/((1-q)*(1-a*t)))
            residual *= (t-a)/(1-a*t)
            if not residual:
                break
        coeff[q] = row
    probs = {}
    for i, j, q in branch.edges:
        for v in (i, j):
            u = (p[v]-q)/(1-q)
            probs[v] = (u, [(1-u)*q*c for c in coeff.get(q, [])])
    return nodes, probs
