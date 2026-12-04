"""Rebuild the endpoint and blocked-witness CNFs and verify all eight LRAT proofs."""
from collections import Counter
from pathlib import Path
import gzip
import hashlib
import json
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
checker = sys.argv[1] if len(sys.argv) > 1 else "lrat-check"
with tempfile.TemporaryDirectory() as directory:
    for row in json.loads((root / "endpoints.json").read_text()):
        cap, end = row["cap"], row["end"]
        points = row["points"]
        assert points == sorted(set(points)) and points[0] == 0 and points[-1] <= end
        counts = Counter(a + b for a in points for b in points)
        assert all(counts[n] for n in range(end + 1)) and max(counts.values()) <= cap
        for unique in (False, True):
            length = end if unique else end + 1
            stem = f"K{cap}_N{length}" + ("_uniq" if unique else "")
            cnf = Path(directory) / (stem + ".cnf")
            proof = Path(directory) / (stem + ".lrat")
            subprocess.run([sys.executable, root / "gen.py", str(cap), str(length), cnf], check=True, stdout=subprocess.DEVNULL)
            if unique:
                lines = cnf.read_text().splitlines()
                magic, form, variables, clauses = lines[0].split()
                lines[0] = f"{magic} {form} {variables} {int(clauses) + 1}"
                block = [-(i + 1) if i in points else i + 1 for i in range(end + 1)]
                lines.append(" ".join(map(str, block)) + " 0")
                cnf.write_text("\n".join(lines) + "\n")
            proof.write_bytes(gzip.decompress((root / (stem + ".lrat.gz")).read_bytes()))
            for path, field in [(cnf, "cnf_sha256"), (proof, "lrat_sha256")]:
                assert hashlib.sha256(path.read_bytes()).hexdigest() == row[("unique_" if unique else "") + field]
            result = subprocess.run([checker, cnf, proof], check=True, capture_output=True)
            assert b"c VERIFIED" in result.stdout.splitlines()
            result_kind = "unique witness" if unique else "infeasible"
            print(f"cap {cap}, N={length}: {result_kind}, LRAT verified")
