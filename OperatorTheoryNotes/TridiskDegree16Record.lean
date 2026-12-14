import OperatorTheoryNotes.TridiskDegree16Record.Checks

/-!
# A homogeneous polynomial of degree 16 with von Neumann ratio at least `6973/5000` on the tridisc

This file proves `C(3) = vonNeumannConstant 3 ≥ 6973/5000 = 1.3946`
(`vonNeumannConstant_three_ge_deg16_bound`), improving the bound `13837/10000` of
`TridiskDegree13Record` (`deg13_sharp_bound_lt_deg16_bound`), and the tensor-power consequence
`C(3m) ≥ (6973/5000)^m` (`deg16_bound_pow_le_vonNeumannConstant`).  This is the largest lower
bound for `C(3)` we are aware of.

The certificate `cert` (`TridiskDegree16Record.Data`) is checked with the integer verifier of
`GaussianIntTridiskCertificate`:

* `p` is a homogeneous polynomial of degree `16` in three variables with Gaussian-rational
  coefficients (denominator `10000`), given through `q(u, v) = p(u, v, 1)`.
* **Supremum.** `sup_{𝔻̄³} |p| ≤ M = 4081441/1000000`: on the two-torus,
  `M² - |q|² = Σ_k w_k |h_k|² + ρ(u, v)` with 289 Gaussian-integer polynomials `h_k` of
  bidegree `≤ (16, 16)`, weights `w_k ≥ 0` and a remainder `ρ` whose constant term dominates
  the `ℓ¹` norm of its other coefficients.  The identity of Laurent polynomials is verified by
  Kronecker substitution at `x = 2^100` (`ere_eq`, `eim_eq`, `tail_ok`), the values of the
  weighted squares being computed in 11 parts (`colsRe0`, …, `colsIm10`).
* **Operators.** Three commuting contractions on `ℂ^51 = ⊕_{k ≤ 16} ℂ³` mapping
  level `k` to level `k + 1` by `3 × 3` Gaussian-rational blocks: they realise, in an orthonormal
  basis, the graded Gorenstein algebra `ℂ[z]/Ann(τ)` of a functional `τ` on forms of degree `16`
  of Waring rank `3` (Hilbert function `1, 3, …, 3, 1`, padded to width `3`).  Commutation
  (`comm_ok`) and the integer factorisations `c (s² - B̃ᴴ B̃) = Σ_r d_r v_r v_rᴴ` (`contr_ok`)
  are checked blockwise.
* **Value.** `p(T) e₀ = val · e_top` with `|val| / M ≥ 6973/5000` (`value_ok`, `ratio_ok`); the
  exact ratio of the certificate is `≈ 1.394618`.

All checks are decided by the kernel (`decide +kernel`, no `native_decide`).  The data were found
numerically (not formalized) by a search over Waring-rank-`3` functionals combined with a Gram
semidefinite program, in the spirit of the graded-operator/SDP method of Hartz and Wang
[M. Hartz, Y. Wang, *On the Schur–Agler norm*, arXiv:2602.14047 (2026)], and rounded to an
exact certificate.  Whether `C(3) < ∞` remains OPEN.
-/

namespace OperatorTheoryNotes
namespace TridiskDegree16Record

open GaussianIntTridiskCertificate PolydiskSchurAglerAndHolbrook

/-- The certified ratio is a von Neumann ratio of a commuting triple of contractions. -/
theorem deg16_ratio_mem_vonNeumannRatios : cert.ratio ∈ vonNeumannRatios 3 :=
  cert.ratio_mem shape ereLit eimLit ere_eq eim_eq betaLit rreLit rimLit beta_le tail_ok scalar_ok
    comm_ok contr_ok value_ok

theorem deg16_ratio_ge : (6973 / 5000 : ℝ) ≤ cert.ratio := by
  have h := cert.le_ratio scalar_ok (by norm_num) ratio_ok
  push_cast at h
  exact h

/-- **`C(3) ≥ 6973/5000`.** -/
theorem vonNeumannConstant_three_ge_deg16_bound :
    ENNReal.ofReal (6973 / 5000) ≤ vonNeumannConstant 3 :=
  (ENNReal.ofReal_le_ofReal deg16_ratio_ge).trans
    (le_vonNeumannConstant deg16_ratio_mem_vonNeumannRatios)

/-- Tensor tower: `C(3m) ≥ (6973/5000)^m`. -/
theorem deg16_bound_pow_le_vonNeumannConstant (m : ℕ) :
    ENNReal.ofReal ((6973 / 5000 : ℝ) ^ m) ≤ vonNeumannConstant (3 * m) :=
  (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) deg16_ratio_ge m)).trans
    (le_vonNeumannConstant
      (HolbrookDeformedQuadratic.pow_mem_vonNeumannRatios_three deg16_ratio_mem_vonNeumannRatios m))

/-- The degree-16 bound improves the bound `13837/10000` of `TridiskDegree13Record`. -/
theorem deg13_sharp_bound_lt_deg16_bound : (13837/10000 : ℝ) < 6973 / 5000 := by norm_num

end TridiskDegree16Record
end OperatorTheoryNotes
