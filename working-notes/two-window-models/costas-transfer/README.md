# Simultaneous transfer under a Costas relation

Under condition (A), the stated Costas relation and a uniform bound on the multiplicity of the first shift among donors, the number of **ordered recipient–donor pairs** passing both designated rows is $\gg N^2$. Recipients and donors already have four representations. The constant depends on the initial donor density as well as the stated bounds. In a separate trace model, fixing the entire trace table and the first multiplier leaves at most two second multipliers. Whether these hypotheses occur with positive density in a genuine asymptotic basis remains open.

[Manuscript](PAPER.md) · [Transfer proof](TRANSFER.md) · [Integer construction](MODEL.md)

**Verification.** The paper passed internal ChatGPT mathematical review with the hypotheses above. No individual A/B/C grade or Lean formalization is recorded. Four programs reproduced the saved outputs. The eight-element field test enumerated 966 marked samples. A separate geometric check gives the two-candidate bound from multiplicative Sidon uniqueness on the trace-one line. The finite examples do not measure the asymptotic constant.

The transfer arguments use earlier additive-combinatorial constructions and counting lemmas. Priority for the specific results is unconfirmed. [Hypergraph removal](https://annals.math.princeton.edu/2007/166-3/p07) · [Nathanson on Bose–Chowla constructions](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2022-198.pdf) · [Alon and Kolountzakis on short differences](https://www.cs.tau.ac.il/~nogaa/PDFS/kol3.pdf)

## Reproduction

Run from this directory with Python 3.10 or later and its standard library.

~~~sh
python3 -B algebra_checks.py
python3 -B integer_model.py
python3 -B prefix_checks.py
python3 -B tetrahedra.py
~~~
