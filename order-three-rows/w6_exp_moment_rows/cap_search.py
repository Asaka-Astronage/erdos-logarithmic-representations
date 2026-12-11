"""Bounded branch-and-bound for the exact three-factor plane-cap question."""
import json
import warnings
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import block_diag, coo_matrix, eye, hstack, kron, vstack
from rows import Space

HERE = Path(__file__).resolve().parent


def solve(p, m):
    s = Space(p)
    d, n = s.proj.shape
    cap = m + 2
    plane = coo_matrix((np.ones(n*d), ((s.offset+s.proj).ravel(),
                                        np.tile(np.arange(n), d))), shape=(p*d, n)).tocsr()
    balanced = kron(eye(d), np.ones((p, 1)), format="csr")
    per_factor = hstack([plane, (cap-m)*balanced])
    count = coo_matrix(np.r_[np.ones(n), np.zeros(d)].reshape(1, -1))
    block = vstack([per_factor, count])
    assigned = hstack([coo_matrix((d, n)), eye(d)])
    matrix = vstack([block_diag([block]*3), hstack([assigned]*3)]).tocsc()
    lower = np.r_[np.tile(np.r_[np.full(p*d, -np.inf), m*p], 3), np.ones(d)]
    upper = np.r_[np.tile(np.r_[np.full(p*d, cap), m*p], 3), np.ones(d)]
    lo = np.zeros(matrix.shape[1])
    for i in range(3):
        lo[i*(n+d)] = 1
    # Independent translations preserve the factor caps. Factor A spans space
    # because cap < mp, so after translating a common linear map fixes a frame.
    assert cap < m*p
    lo[[1, p, p*p]] = 1
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", message="Unrecognized options detected")
        res = milp(np.zeros(len(lo)), integrality=np.ones(len(lo)),
                   bounds=Bounds(lo, np.ones(len(lo))),
                   constraints=LinearConstraint(matrix, lower, upper),
                   options={"time_limit": 6, "threads": 1, "random_seed": 6})
    out = dict(p=p, m=m, cap=cap, status=int(res.status), message=res.message)
    if res.x is not None:
        fs = [np.flatnonzero(res.x[i*(n+d):i*(n+d)+n] > .5) for i in range(3)]
        metrics = s.characterize(fs)
        assert all(len(f) == p*m for f in fs)
        assert max(metrics["Pf"]) <= cap and metrics["cross"] == [m**3]*2
        out.update(factors=[f.tolist() for f in fs], metrics=metrics)
    return out


if __name__ == "__main__":
    results = []
    for p in (3, 5, 7, 11, 13):
        for m in (2, 3):
            row = solve(p, m)
            results.append(row)
            print(p, m, row["status"], row.get("metrics", {}).get("Pf"), flush=True)
            (HERE / "cap_search.json").write_text(json.dumps(results, indent=1)+"\n")
