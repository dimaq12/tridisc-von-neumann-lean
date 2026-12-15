# Lower bounds for the tridisc von Neumann constant

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25173364.svg)](https://doi.org/10.5281/zenodo.25173364)

Author: Dmitry Serikov (dmitry.serikoff@gmail.com) · Repository: https://github.com/dimaq12/tridisc-von-neumann-lean · Zenodo DOI: [10.5281/zenodo.25173364](https://doi.org/10.5281/zenodo.25173364) (all versions: [10.5281/zenodo.25173363](https://doi.org/10.5281/zenodo.25173363))

Lean 4 formalisation accompanying the paper
[*Lower bounds for the tridisc von Neumann constant via graded Gorenstein models*](paper/tridisc_von_neumann.pdf).

For a $d$-tuple $T = (T_1,\dots,T_d)$ of commuting contractions on a Hilbert space $\mathcal H$
and a polynomial $p$, let $C(d)$ be the least constant with $\|p(T)\| \le C(d)\,\|p\|_\infty$,
$\|p\|_\infty = \sup_{z \in \mathbb D^d} |p(z)|$. By Andô's inequality $C(2) = 1$; whether
$C(3) < \infty$ is open. Let $C(3,n)$ be the constant for homogeneous polynomials of degree $n$.
We show $C(3) \ge C(3,16) \ge 6973/5000 = 1.3946$ and $C(3) \ge C(3,13) \ge 13837/10000$. The
witnesses are homogeneous polynomials evaluated on graded models attached to the apolar algebra
$\mathbb C[z_1,z_2,z_3]/\operatorname{Ann}(F)$ of a ternary form $F$ of Waring rank $3$; each
bound is reduced to a blockwise $3\times 3$ LDL contractivity check and a Hermitian sum-of-squares
certificate on $\mathbb T^2$, verified by the Lean kernel. The library also contains an explicit
uniform bound $\sup_n C(3,n) \le 12.11$ via Andô's dilation (the supremum may be taken over the
open tridisc; the open/closed equivalence is formalised), a degree-free $O(\log k)$ bound when one
contraction is nilpotent of order $k$, a lower bound $\frac14\log(n+2)$ for the factorizations in
Hartz's one-variable argument, and a norm bound for polynomials in square-zero operators.

## Main results

| Result | Lean declaration |
|---|---|
| $C(3) \ge 6973/5000$ (degree 16) | `TridiskDegree16Record.vonNeumannConstant_three_ge_deg16_bound` |
| same, Hilbert-space definition with strict contractions | `TridiskHilbertBridge.vonNeumannConstantHilbert_three_ge_deg16_bound` |
| $C(3) \ge 13837/10000$ (degree 13) | `TridiskDegree13Record.vonNeumannConstant_three_ge_deg13_sharp_bound` |
| $C(3m) \ge (6973/5000)^m$ | `TridiskDegree16Record.deg16_bound_pow_le_vonNeumannConstant` |
| certificate soundness | `GaussianIntTridiskCertificate.TridiskCert.le_ratio` |
| $\sup_n C(3,n) \le 12.11$ | `TridiskImprovedConstantAndBridge.norm_triOp_le_improved_numeric` |
| $\|p(T)\|\le 12.11\sup_{\mathbb D^3}\lvert p\rvert$ for homogeneous $p\in\mathbb C[z_1,z_2,z_3]$ (Hilbert space) | `TridiskImprovedConstantAndBridge.norm_commEval_le_improved_numeric_of_isHomogeneous` |
| open versus closed polydisc | `TridiskImprovedConstantAndBridge.sup_openPolydisk_le_iff_closedPolydisk` |
| Hilbert-space constant: open versus closed polydisc | `TridiskImprovedConstantAndBridge.vonNeumannRatiosHilbert_eq_openPolydisk` |
| nilpotent $T_3$: $O(\log k)$ in any degree | `TridiskNilpotentAndFactorizationLowerBound.norm_polyOp_le_of_nilpotent` |
| factorization lower bound $\frac14\log(n+2)$ | `TridiskNilpotentAndFactorizationLowerBound.log_le_four_mul_factorization` |
| Andô's inequality (dilation of a commuting pair) | `AndoDilationTheorem.andoPair` |
| square-zero operators | `SquareZeroSchwarzPick.norm_aeval_le_of_sq_eq_zero` |

All names are in the namespace `OperatorTheoryNotes`; the first component is the module. The
appendix of the paper maps every formalised statement to its declaration. The constant $C(3,n)$
itself is not defined in Lean; the homogeneity of the witnesses is checked as part of the
certificates. The numerical Waring-rank-3 ratios for $n \le 16$ reported in the paper are
floating-point computations, not theorems.

The paper is identical to the copy in [operator-theory-lean](https://github.com/dimaq12/operator-theory-lean). The
certificates for degrees $4, 5, 6, 8$ cited in it are formalised only in that companion library;
they are not included here because their kernel checks need considerably more memory.

## Building

The library uses Lean `leanprover/lean4:v4.36.0` and Mathlib (`v4.36.0`, pinned in `lake-manifest.json`).

```
lake exe cache get && lake build
```

The axiom audit prints the axioms of every public theorem and definition of the library:

```
lake env lean AxiomAudit.lean
```

All 2757 entries depend at most on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`; there is no `sorry` and no use of `native_decide` (`Lean.ofReduceBool`).

## Contents

| Path | Description |
|---|---|
| `OperatorTheoryNotes/` | Lean 4 library, 50 modules (namespace `OperatorTheoryNotes`); the certificate modules `TridiskDegree13Record` and `TridiskDegree16Record` are split into part files in subdirectories of the same name |
| `OperatorTheoryNotes.lean` | root file importing all modules |
| `AxiomAudit.lean` | `#print axioms` for every public declaration |
| `scripts/` | Python scripts reproducing the numerical experiments of the paper (see `scripts/README.md`) |
| `paper/tridisc_von_neumann.tex`, `.pdf` | the paper (with `tridisc_refs.bib`) |

The modules are the minimal set closed under `import` containing the modules cited in the
paper.

## License

Apache License 2.0, see `LICENSE`.
