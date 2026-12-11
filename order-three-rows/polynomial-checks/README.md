# Polynomial curves and independent finite-field checks

For a particular coloured triple, bounded fibre size and surjectivity are separate conditions. Testing just that triple also leaves the monochromatic and repeated-colour triples in the uncoloured union unexamined. The scripts in this directory implement independent finite-field comparisons from the original investigation.

* The weighted moment-curve experiments compare the fraction of missing targets with the independent prediction. Run `python3 check_A.py` or `python3 check_A2.py` in this directory (NumPy).
* The sign comparison uses interpolation of a Sylvester determinant and the quadratic character of its discriminant. Run `python3 check_B.py`.
* Birationality of the addition map on a symmetric square times a curve alone does not force the last curve to be a line. For the moment curve and the reflected polynomial curve (t, −t², t³ + κt), positive-dimensional fibres are possible. The original argument bounded the degrees of two terms separately where only their sum was controlled. The corrected statement requires the quasi-finiteness hypothesis. Run `python3 check_D.py` for the finite examples.
* The large-characteristic statements for Construction K include exceptional primes. In particular p = 173 must be treated separately. The degree-four obstruction concerns one coloured sum map. Run `python3 check_E1.py` and `python3 check_E2.py` for the original sample primes. See the linked correction for the exceptional fibre and the proofs.

The independent calculations were separate implementations of the original examples. The mixed-curve and degree-four arguments subsequently received a separate Codex review with corrections. No formal A/B/C grade, Lean proof or independent ChatGPT web review is recorded. [Corrected derivations](../w1_review/README.md) · [Six-curve counterexample](../w3_curves_close/README.md) · [Original algebraic setup](../../ORDER-THREE-CURVES.md)

[Weighted-curve calculations](weighted-curves.md) and [degree-two derivations](degree-two.md) include the original mathematical constructions.

- [符号の結びつきと割線曲面](sign-relations.md)

- [混合型のファイバーと判別式](mixed-fibres.md)

- [色付き和の写像と折り目の障害](polynomial-obstructions.md)

The exceptional fibre above (171,139,54) has exactly 173 coloured triples, all on one affine line. Run `python3 exception_173.py` for a direct check using all 29,929 choices of the first two parameters. [Exact verifier](exception_173.py)
