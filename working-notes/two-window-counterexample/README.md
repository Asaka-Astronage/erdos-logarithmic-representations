# A counterexample to simultaneous nonsaturation in two windows

Let $N=4L$, $P\subset[0,N)\cap\mathbb Z$, and let $U(n)$ count unordered pairs of **distinct** elements of $P$ summing to $n$. Require $U(n)\le4$ for every $n\ge L$, including sums beyond $N$. For every fixed short-difference cutoff $H$, there are examples with no positive difference at most $H$ in which both windows $[L,2L)$ and $[2L,4L)$ approach the same proportions: two thirds of targets have one representation and one third have four. The paper also treats cutoffs $H(N)=o(\sqrt N)$.

This refutes the proposed finite inequality (Q) with a moving starting point. The version with a fixed start $n_*$ for the cap $U(n)\le4$, and the original Erdős–Turán conjecture, remain open. The construction combines a low progression with translates chosen using the classical quadratic-residue Sidon construction. [Erdős and Turán, §I](https://doi.org/10.1112/jlms/s1-16.4.212)

[Definition of the deficit, proof and finite examples](PROOF.md) · [Earlier fixed-difference obstruction](fixed-differences.md)

**Verification.** Written counterexample with independently reconstructed finite checks. No formal project grade, ChatGPT referee acceptance, or Lean proof is recorded. For $H=2$, $q=3$, the independent checker gives maximum representation count 4 throughout and deficits about 15.20, 2.113, and 0.4227 at widths $4C,16C,64C$. The limit follows from the paper estimate.

Run the author's tests with the Python standard library. The three independent checks also require NumPy.

~~~sh
python3 -B check.py all
python3 -B et_q_counter_check.py 4
python3 -B et_q_counter_check.py 16
python3 -B et_q_counter_check.py 64
~~~

The later [three model theorems](../two-window-models/README.md) distinguish the moving window endpoint $L$ from the fixed start $n_*$ of the representation cap.
