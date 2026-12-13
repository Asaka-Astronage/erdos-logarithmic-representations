# Mixed representations on a translated finite plane

With the previous stages fixed and the new table size fixed, the maximum number of mixed representations at prime 397 falls from 312 to 307 in the tested table. A second computation changes the history and gives 304. The paper proves a displacement and incidence identity for one plane, proposes an obstruction to low-degree recoding for a standard parabola, and gives finite modular rank witnesses. The 16-plane, all-stage control needed for the original additive-basis problem remains open. [Paper, conditions and prior work](ET.md) · [Original construction](../README.md)

**Verification.** Grade B scope for the single-plane lemmas and restricted degree argument; grade C for the finite tables. Lean verifies `prime_menu`, `main_plane` and `incidence`; the degree argument is a paper proof. The finite table check recomputes the selected counts by integer addition after an FFT search. No separate ChatGPT referee decision or external peer review is recorded for this manuscript.

From this directory run the following with Python 3, NumPy, SciPy and a C++17 compiler. The original input tables are part of this repository.

```sh
tmp=$(mktemp -d)
python3 -IB checks/mixed.py --mac-ref ../order-three-rows/energy-and-coverage/stage_results.json --save "$tmp/mixed.json"
python3 -IB checks/degree.py --history "$tmp/mixed.json"
python3 -IB checks/rank_test.py --repair ../order-three-rows/w7_unrestricted_cover/repair.jsonl
```

From the repository root, use the pinned Lean/mathlib project. Run `lake exe cache get` and `lake env sh mixed-plane-incidence/check-lean.sh`. This compiles the three required modules and checks the new file. [Axiom check](logs/mixed_lean.txt)
