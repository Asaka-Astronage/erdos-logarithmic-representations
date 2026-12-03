"""Independent small enumeration and direct checks of recorded witnesses."""
import json
from pathlib import Path

from verify import representations, verify_set


def scan(k, limit, n0, global_cap):
    # Advance one INTEGER at a time and recompute sums independently of DFS.
    prefixes = [()]
    for n in range(limit + 1):
        survivors = []
        for prefix in prefixes:
            for candidate in (prefix, (*prefix, n)):
                members = set(candidate)
                count = sum(n-a in members for a in candidate)
                if n >= n0 and not 1 <= count <= k:
                    continue
                if global_cap and max(representations(candidate).values(), default=0) > k:
                    continue
                survivors.append(candidate)
        if not survivors:
            return n-1, set(prefixes)
        prefixes = survivors
    raise ValueError("limit did not reach extinction")


def check_runs(runs):
    for run in runs:
        N = run["best_N"]
        for witness in run["sets"]:
            verify_set(witness, run["k"], N, run["n0"], run["mode"])


if __name__ == "__main__":
    evidence = Path(__file__).resolve().with_name("results.json")
    record = json.loads(evidence.read_text())
    small = record["small_exact"]
    for run in small:
        k, N, mode = run["k"], run["best_N"], run["mode"]
        best, sets = scan(k, N+1, 0, mode == "global")
        if (best, sets) != (N, {tuple(a) for a in run["sets"]}):
            raise ValueError(f"DFS regression disagrees at {k}, {mode}")
    local6 = record["k6_local_sharded"]
    finished = [r for r in local6 if r["status"] == "exhausted"]
    if finished:
        for row in finished[1:]:
            if row["best_N"] != finished[0]["best_N"] or row["sets"] != finished[0]["sets"]:
                raise ValueError("k=6 local implementations disagree")
    global6 = record["k6_global_exact"]
    if global6["levels"] != record["literature"]["BCC"]["k6_levels_including_empty"]:
        raise ValueError("k=6 global totals differ from BCC")
    for a in global6["longest_sets"]:
        verify_set(a, 6, a[-1], 0, "global")
    recorded = [*small, *record["cofinite_exact"], global6, *local6,
                *record["pilots"].values()]
    check_runs(recorded)
    print(f"Checked all witnesses in {len(recorded)} runs and exact small extrema")
