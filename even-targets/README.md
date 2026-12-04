# Ordered representations on even targets

Write $E=\{a/2:a\in A,\ a\text{ even}\}$ and $O=\{(a-1)/2:a\in A,\ a\text{ odd}\}$. Then $r_A(2m)=r_E(m)+r_O(m-1)$, with negative arguments assigned zero. Unboundedness on the even targets alone, if they are eventually all covered, would imply the full Erdős–Turán assertion. A uniform cap of two on all even targets forces each component to be Sidon. The standard Sidon counting estimate for unordered sums through $x$ is $(\pi/8+o(1))x$ per component, so the two together cannot cover a tail. This argument concerns the uniform cap two. The general bounded case remains open. [Related counting argument](../CONVEX-GAPS.md)

Grade C exploratory computation and a written special-case observation. A dedicated ChatGPT review, Lean proof and independent audit are unrecorded. The SciPy MILP script distinguishes solver limits from certified outcomes through its returned status. Its finite observations are separate from the counting argument.

[Finite even-target examples and corrected pair counts](finite-prefixes/README.md) give explicit witnesses on thirteen intervals through 150.
