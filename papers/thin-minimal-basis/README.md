# A thin asymptotic basis with sublogarithmic representation function

One asymptotic basis has both the square-root counting bound and pointwise ordered representation bound O(log n / log log n). Section 7 modifies it to obtain a minimal basis with both properties. Theorem L and the thinness of its seed are checked in Lean. The minimality argument is a grade B paper proof accepted in internal ChatGPT mathematical review. Independent formalization of that argument is unrecorded. The paper compares the construction with Erdős–Nathanson, Larsen and the lower-bound literature. This is the completed 12-page author draft. [PDF](main.pdf) · [LaTeX source](main.tex) · [Proof and finite check of minimality](../../working-notes/minimal-thin-basis/README.md) · [Formal seed](../../LOG_BOUND.md)

Build from this directory with `tectonic main.tex`.

## December 9 revision

The authorship section now specifies which parts Codex and Claude produced, which claims Lean verified, and what the separate ChatGPT review covered. It records that no human has checked the mathematics. Theorem L is the project’s grade-A result. The mathematical statements and proofs, including Corollary M, already appeared in the preceding version. [Formal verification and independent checks](../../FORMALIZATION.md)

The local publication copy was rebuilt with Tectonic and all twelve pages agreed in extracted text with the supplied PDF. The TeX SHA-256 is `5ebae9914245721cd068f2bbc472121aed88306f20b4c86c7fb217a621c5325f`. Hexagon posted version 1 on December 9. Its public source archive contains a single file, `main.tex`, which matches the GitHub TeX byte for byte. Hexagon’s twelve-page PDF was typeset with pdfTeX. The PDF here is the Tectonic build. [Hexagon v1](https://hexagonmath.org/abs/2612.00888v1) · [Deposited source](https://hexagonmath.org/src/2612.00888v1) · [Publisher PDF](https://hexagonmath.org/pdf/2612.00888v1)
