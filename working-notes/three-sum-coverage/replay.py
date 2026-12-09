"""Recompute all finite tables with the direct and independent implementations."""

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

BASE = Path(__file__).resolve().parent


def output(*args):
    return subprocess.check_output([str(x) for x in args], text=True)


def trials(build):
    for name in ("link", "colored", "union"):
        subprocess.run(
            [
                os.environ.get("CC", "cc"),
                "-O3",
                "-std=c11",
                str(BASE / (name + ".c")),
                "-o",
                str(build / name),
            ],
            check=True,
        )
    colors = "".join(output(build / "colored", p, 3, 300) for p in (11, 13, 17, 19, 23))
    unions = "".join(
        output(build / "union", *row)
        for row in [
            (3, 1, 13, 17, 23, 29, 31, 37, 41),
            (4, 1, 53, 71, 89, 101, 127, 163, 199, 251),
            (4, 2, 101, 163, 199, 251),
        ]
    )
    links = "".join(
        output(build / "link", *row)
        for row in [
            (3, 101, 1, 2, 3),
            (3, 211, 1, 2, 3),
            (3, 211, 1, 2, 3, 5),
            (2, 101, 1, 2, 35),
            (2, 101, 1, 3, 7),
        ]
    )
    groups = output(sys.executable, "-B", BASE / "s6.py")
    fft = output(sys.executable, "-B", BASE / "fft_check.py")
    return tables(colors, unions, links, groups, fft)


def tables(colors, unions, links, groups, fft):
    return {
        "colored_trials": colors.splitlines(),
        "affine_unions": unions.splitlines(),
        "type_coverage": links.splitlines(),
        "group_actions": groups.splitlines(),
        "independent": fft.splitlines(),
    }


if __name__ == "__main__":
    reference = json.loads((BASE / "counts.json").read_text())
    with tempfile.TemporaryDirectory() as directory:
        observed = trials(Path(directory))
    for name, values in observed.items():
        if values != reference[name]:
            raise SystemExit(f"Mismatch in {name}")
        print(f"{name}: {len(values)} rows matched")
