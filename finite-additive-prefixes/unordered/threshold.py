from sat import solve

for endpoint in (53, 54, 55, 56):
    witness = solve(endpoint, 2)
    print(endpoint, "UNSAT" if witness is None else witness, flush=True)
