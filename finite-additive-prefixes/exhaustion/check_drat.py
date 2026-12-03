"""Small independent ASCII DRAT checker. Use drat-trim for large proofs."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path


class Formula:
    def __init__(self):
        self.clauses = Counter()
        self.occurrences = defaultdict(set)
        self.units = set()

    def add(self, clause):
        self.clauses[clause] += 1
        if self.clauses[clause] == 1:
            for lit in clause:
                self.occurrences[lit].add(clause)
            if len(clause) == 1:
                self.units.update(clause)

    def remove(self, clause):
        if not self.clauses[clause]:
            return
        self.clauses[clause] -= 1
        if not self.clauses[clause]:
            del self.clauses[clause]
            for lit in clause:
                self.occurrences[lit].remove(clause)
            if len(clause) == 1:
                self.units.difference_update(clause)

    def rup(self, clause):
        if frozenset() in self.clauses:
            return True
        pending = list(self.units)
        pending.extend(-lit for lit in clause)
        assigned = set()
        for lit in pending:
            if -lit in assigned:
                return True
            if lit in assigned:
                continue
            assigned.add(lit)
            for other in self.occurrences[-lit]:
                remaining = 0
                for candidate in other:
                    if candidate in assigned:
                        break
                    if -candidate not in assigned:
                        if remaining:
                            break
                        remaining = candidate
                else:
                    if not remaining:
                        return True
                    pending.append(remaining)
        return False

    def redundant(self, clause, pivot):
        if self.rup(clause):
            return True
        if not pivot:
            return False
        return all(self.rup(clause | (other - {-pivot}))
                   for other in self.occurrences[-pivot])


def check(cnf, proof):
    formula = Formula()
    with cnf.open() as file:
        header = next(file).split()
        if len(header) != 4 or header[:2] != ["p", "cnf"]:
            raise ValueError("expected one-line DIMACS header")
        variables, count = map(int, header[2:])
        for line in file:
            literals = list(map(int, line.split()))
            if not literals or literals[-1] or any(
                not 1 <= abs(lit) <= variables for lit in literals[:-1]
            ):
                raise ValueError("invalid DIMACS clause")
            formula.add(frozenset(literals[:-1]))
            count -= 1
        if count:
            raise ValueError("DIMACS clause count differs")
    with proof.open() as file:
        for step, line in enumerate(file, 1):
            fields = line.split()
            if not fields or fields[0] == "c":
                continue
            delete = fields[0] == "d"
            literals = list(map(int, fields[delete:]))
            if not literals or literals[-1] or 0 in literals[:-1]:
                raise ValueError(f"invalid proof line {step}")
            clause = frozenset(literals[:-1])
            if delete:
                formula.remove(clause)
            elif not formula.redundant(clause, literals[0]):
                raise ValueError(f"redundancy check failed at proof line {step}")
            elif not clause:
                return
            else:
                formula.add(clause)
    raise ValueError("proof never derives the empty clause")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("proof", type=Path)
    args = parser.parse_args()
    check(args.cnf, args.proof)
    print("s VERIFIED")
