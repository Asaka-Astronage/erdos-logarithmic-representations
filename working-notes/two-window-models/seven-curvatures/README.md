# Feasible quadruples and the seven-curvature example

An infinite sparse set has global ordered representation count at most 8 and positive difference multiplicities at most 99. Along a sequence of cuts, its four-representation targets can fail the preceding sufficient collision test on a positive proportion, while still having quadratically many feasible alternative quadruples in the scale parameter. The set has arbitrarily large gaps and is not an asymptotic basis. The corresponding claim for bases remains open.

[Manuscript and proofs](PAPER.md)

**Verification.** The paper passed internal ChatGPT mathematical review with the scope stated above. No individual A/B/C rating or Lean formalization is recorded. The accompanying finite calculations were rerun. The three independent seven-band scripts below reconstruct the formulas separately and test finite parameters. The infinite construction and asymptotic count rely on the paper.

The paper builds on the following earlier methods. Priority for the specific result is unconfirmed. [Erdős and Turán](https://doi.org/10.1112/jlms/s1-16.4.212) · [Sándor](https://math.bme.hu/~csandor/Publications/ErdosTuran.pdf) · [Nešetřil and Serra](https://www.impan.pl/shop/en/publication/transaction/download/product/83685)

## Reproduction

Run from this directory with Python 3.10 or later and its standard library.

~~~sh
python3 -B check.py
python3 -B distinct.py
python3 -B packing.py
python3 -B transfer.py
python3 -B two_shifts.py
python3 -B et_r11_sevenbands_check.py 23 1 200
python3 -B et_r11_sevenbands_check.py 61 1 8
python3 -B et_r11_sevenbands_check.py 101 1 6
python3 -B et_r11_level4_count.py 31 2
python3 -B et_r11_level4_opt.py 31
~~~
