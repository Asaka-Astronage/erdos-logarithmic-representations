# Eight ordered representations in asymptotic bases of order two

> **Priority (added 30 November 2026).** Jana Hesse's manuscript *On representation counts of asymptotic additive bases of order two* ([GitHub `azxer-gif/erdos-turan-lower-bound-8`](https://github.com/azxer-gif/erdos-turan-lower-bound-8/tree/8851938685892275deca53cf90b0b3d2d14fea61), first commit 29 November 2026, 02:44 UTC, with Lean sources) states this theorem as Theorem 1.1(1), with the same counting convention and finitely many exceptions allowed. It appeared one day before the proof here, which was found and formalized without knowledge of that manuscript. The proof of `arbitrarily_large_eight` here is therefore an independent proof and an independent Lean formalization of Hesse's theorem, not a new theorem.
>
> The density statements are not stated in Hesse's manuscript, but they follow by a short argument from its moment estimates (3.3)–(3.4) and the certificate (4.4). This package is not being submitted as a new result.

Let $A$ be a set of nonnegative integers such that every sufficiently large integer belongs to $A+A$. Write $r_A(n)$ for the number of ordered pairs from $A$ summing to $n$, and $E=\{n:r_A(n)\ge8\}$. For example, two distinct summands contribute twice and a diagonal pair contributes once. The Challenge defines this count by filtering Mathlib's antidiagonal. The Solution proves its equality to the development's count by reflexivity. [Challenge](Challenge.lean) · [Solution](Solution.lean)

| Compared theorem in namespace `ET8` | Conclusion |
|---|---|
| `arbitrarily_large_eight` | For each cutoff $N$, some $n\ge N$ belongs to $E$. |
| `positive_lower_density_eight` | If $r_A$ is uniformly bounded, there are $\delta>0$ and $x_0$ with $\#(E\cap[0,x])\ge\delta x$ for every integer $x\ge x_0$. |
| `lower_log_density_eight` | For each uniform real bound $K\ge8$, the lower logarithmic density of $E$ is at least $2(134/125-(8-4\sqrt3))/((K-2)(K-6))$. |
| `lower_log_density_eight_cap_eight` | If $r_A(n)\le8$ for all $n$, the lower logarithmic density exceeds $1/30000$. |

The natural-density conclusion describes what a bounded counterexample to the Erdős–Turán conjecture would have to look like. Equivalently, lower natural density zero for $E$ forces $r_A$ to be unbounded. The explicit numerical constant applies to the liminf of the sum of $1/n$ over positive members of $E$ through $x$, divided by $\log x$. [Density](Density.lean) · [Logarithmic density](LogDensity.lean)

## Where the eight enters

Assume an eventual cap of seven. Outside the initial exceptions and diagonal sums, the possible representation counts are 2, 4 and 6, so $r^2\le8r-12$. If the generating function for $A$ is squared, its coefficients are the self-convolution of the original coefficients. This identity ties the two moment estimates together. Their weighted second and fourth moments force a normalized moment ratio below $134/125$, using $8-4\sqrt3<134/125$. At degree 32 the Gram and trace constraints exclude this ratio. The Lean proof checks an integer sum-of-squares certificate derived from 578 stored vectors. At the next cap the relaxed moment constraints admit a Gaussian model with ratio 2, which explains why the method stops at eight. [Tail contradiction](ET8.lean) · [Analytic obstruction](NoDiscLaw.lean) · [Certificate assembly](JetCheck.lean) · [Manuscript](../LIMSUP-EIGHT.tex)

For the density extension, retain the excess from the level $E$ under a uniform cap $K$. Its coefficient in the quadratic inequality is $(K-2)(K-6)$. Cutoffs where $E$ has very small relative cardinality furnish long intervals in the logarithm of the scale with small Abel mass, contradicting the same moment obstruction. Starting instead along cutoffs with low harmonic ratio gives the stated quantitative bound. The natural-density proof uses moving windows directly. [Level inequality](DensityLevel.lean) · [Sparse windows](SparseWindows.lean) · [Abel mass](LogMass.lean) · [Harmonic comparison](Harmonic.lean)

## Prior work and review

In the literature surveyed on 30 November 2026, the unconditional asymptotic lower bound with a proof we could verify was six infinitely often, by Konstantoulas. Borwein–Choi–Chu's Theorem 1.1 assumes positive coefficients at every index starting at zero and obtains a supremum of at least eight. Their finite modification preserves boundedness but can increase the numerical cap. [Konstantoulas (2013)](https://doi.org/10.4064/aa159-4-1) · [Borwein–Choi–Chu, author manuscript](https://www.sfu.ca/~schoia/paper/erdos.pdf)

Li–Chen (2017), Ding–Zhao (2023) and Ding–Sun–Zhao (2026) attribute the asymptotic infinitely-often assertion to BCC. We did not locate an unconditional proof of that assertion in those papers. Li–Zhang (2026) obtain it with an additional lower Abel-density hypothesis on the level four. Hesse (29 November 2026, Theorem 1.1(1)) proves `arbitrarily_large_eight` and has priority. The density conclusions follow briefly from the same manuscript's estimates (3.3)–(3.4) and certificate (4.4). Codex produced the proof and formalization. Claude (Opus) and ChatGPT independently reviewed the analytic argument and checked the arithmetic certificate. ChatGPT also reviewed the density extension. Human expert review is pending. [Li–Chen](https://doi.org/10.1017/S0004972717000302) · [Ding–Zhao](https://arxiv.org/abs/2307.12311v6) · [Ding–Sun–Zhao](https://arxiv.org/abs/2607.06167v1) · [Li–Zhang](https://arxiv.org/abs/2605.30922v1) · [Hesse](https://github.com/azxer-gif/erdos-turan-lower-bound-8/tree/8851938685892275deca53cf90b0b3d2d14fea61) · [Provenance and references](formalization.yaml)

## Reproduce the checks

Use a fresh checkout of the published commit, with Elan installed. From the repository root run the following commands. The manifest fixes Mathlib and all transitive dependencies. The local project output is empty at the start.

```sh
cd palomar-limsup8
shasum -a 256 -c SHA256SUMS
lake exe cache get
test ! -e .lake/build
lake build
lake env lean Solution.lean
lake env sh -ec 'for f in *.lean; do leanchecker -v "${f%.lean}"; done'
```

On Linux with `bwrap`, the following reproduces the starter's Comparator configuration for the three bundled kernels. Run it from the same project directory.

```sh
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "$config" "$(lean --print-prefix)" <<'PY'
import json, sys
from pathlib import Path
config = json.loads(Path("comparator.json").read_text())
bin_dir = Path(sys.argv[2]) / "bin"
config["external_kernels"] = {
    "nanoda": [str(bin_dir / "nanoda_bin")],
    "con-ron": [str(bin_dir / "con-ron")],
}
Path(sys.argv[1]).write_text(json.dumps(config))
PY
lake comparator --config "$config"
```

For each negative control use a separate disposable checkout at the same revision. In the first Challenge add `+ 1` after the filtered antidiagonal's `.card`. In the second change the denominator of `logRatioEight` from `Real.log x` to `Real.log x + 1` (parenthesized). Leave Solution unchanged and rerun Comparator. Each run should exit with status 1 and name the altered definition. The local log records the equivalent test against one fixed solution export. [Build and replay log](VERIFY.log) · [Comparator and mutation log](COMPARATOR.log)

For the official full preflight select `palomar-limsup8` in the repository's **Palomar mechanical preflight** workflow. Use the exact pushed commit whose mechanical report passes. [Submission requirements](REQUIREMENTS.md) · [Repository license](../LICENSE)
