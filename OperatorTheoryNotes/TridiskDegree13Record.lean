import OperatorTheoryNotes.TridiskDegree13Record.Checks

/-!
# A homogeneous polynomial of degree 13 with von Neumann ratio at least `13837/10000` on the tridisc

This file proves `C(3) = vonNeumannConstant 3 ≥ 13837/10000 = 1.3837`
(`vonNeumannConstant_three_ge_deg13_sharp_bound`), improving the bound `13443/10000` of
`TridiskOcticRecord` (`octic_bound_lt_deg13_bound`), and the tensor-power consequence
`C(3m) ≥ (13837/10000)^m` (`deg13_sharp_bound_pow_le_vonNeumannConstant`).  This bound is
superseded by `C(3) ≥ 6973/5000` in degree 16
(`TridiskDegree16Record.vonNeumannConstant_three_ge_deg16_bound`).

The certificate `cert` (`TridiskDegree13Record.Data`) is checked with the integer verifier of
`GaussianIntTridiskCertificate`:

* `p` is a homogeneous polynomial of degree `13` in three variables with Gaussian-rational
  coefficients (denominator `10000`), given through `q(u, v) = p(u, v, 1)`.
* **Supremum.** `sup_{𝔻̄³} |p| ≤ M = 1606527/250000`: on the two-torus,
  `M² - |q|² = Σ_k w_k |h_k|² + ρ(u, v)` with 196 Gaussian-integer polynomials `h_k` of
  bidegree `≤ (13, 13)`, weights `w_k ≥ 0` and a remainder `ρ` whose constant term dominates
  the `ℓ¹` norm of its other coefficients.  The identity of Laurent polynomials is verified by
  Kronecker substitution at `x = 2^101` (`ere_eq`, `eim_eq`, `tail_ok`), the values of the
  weighted squares being computed in 7 parts (`colsRe0`, …, `colsIm6`).
* **Operators.** Three commuting contractions on `ℂ^42 = ⊕_{k ≤ 13} ℂ³` mapping
  level `k` to level `k + 1` by `3 × 3` Gaussian-rational blocks: they realise, in an orthonormal
  basis, the graded Gorenstein algebra `ℂ[z]/Ann(τ)` of a functional `τ` on forms of degree `13`
  of Waring rank `3` (Hilbert function `1, 3, …, 3, 1`, padded to width `3`).  Commutation
  (`comm_ok`) and the integer factorisations `c (s² - B̃ᴴ B̃) = Σ_r d_r v_r v_rᴴ` (`contr_ok`)
  are checked blockwise.
* **Value.** `p(T) e₀ = val · e_top` with `|val| / M ≥ 13837/10000` (`value_ok`, `ratio_ok`); the
  exact ratio of the certificate is `≈ 1.383785`.

All checks are decided by the kernel (`decide +kernel`, no `native_decide`).  The data were found
numerically (not formalized) by a search over Waring-rank-`3` functionals combined with a Gram
semidefinite program, in the spirit of the graded-operator/SDP method of Hartz and Wang
[M. Hartz, Y. Wang, *On the Schur–Agler norm*, arXiv:2602.14047 (2026)], and rounded to an
exact certificate.  Whether `C(3) < ∞` remains OPEN.
-/

namespace OperatorTheoryNotes
namespace TridiskDegree13Record

open GaussianIntTridiskCertificate PolydiskSchurAglerAndHolbrook

/-- The certified ratio is a von Neumann ratio of a commuting triple of contractions. -/
theorem deg13_ratio_mem_vonNeumannRatios : cert.ratio ∈ vonNeumannRatios 3 :=
  cert.ratio_mem shape ereLit eimLit ere_eq eim_eq betaLit rreLit rimLit beta_le tail_ok scalar_ok
    comm_ok contr_ok value_ok

theorem deg13_ratio_ge : (13837 / 10000 : ℝ) ≤ cert.ratio := by
  have h := cert.le_ratio scalar_ok (by norm_num) ratio_ok
  push_cast at h
  exact h

/-- **`C(3) ≥ 13837/10000`.** -/
theorem vonNeumannConstant_three_ge_deg13_sharp_bound :
    ENNReal.ofReal (13837 / 10000) ≤ vonNeumannConstant 3 :=
  (ENNReal.ofReal_le_ofReal deg13_ratio_ge).trans
    (le_vonNeumannConstant deg13_ratio_mem_vonNeumannRatios)

/-- Tensor tower: `C(3m) ≥ (13837/10000)^m`. -/
theorem deg13_sharp_bound_pow_le_vonNeumannConstant (m : ℕ) :
    ENNReal.ofReal ((13837 / 10000 : ℝ) ^ m) ≤ vonNeumannConstant (3 * m) :=
  (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) deg13_ratio_ge m)).trans
    (le_vonNeumannConstant
      (HolbrookDeformedQuadratic.pow_mem_vonNeumannRatios_three deg13_ratio_mem_vonNeumannRatios m))

theorem deg13_ratio_ge_req : (689 / 500 : ℝ) ≤ cert.ratio :=
  le_trans (by norm_num) deg13_ratio_ge

/-- **`C(3) ≥ 689/500`** (a rounded form of `vonNeumannConstant_three_ge_deg13_sharp_bound`). -/
theorem vonNeumannConstant_three_ge_deg13_bound :
    ENNReal.ofReal (689 / 500) ≤ vonNeumannConstant 3 :=
  (ENNReal.ofReal_le_ofReal deg13_ratio_ge_req).trans
    (le_vonNeumannConstant deg13_ratio_mem_vonNeumannRatios)

/-- Tensor tower: `C(3m) ≥ (689/500)^m`. -/
theorem deg13_bound_pow_le_vonNeumannConstant (m : ℕ) :
    ENNReal.ofReal ((689 / 500 : ℝ) ^ m) ≤ vonNeumannConstant (3 * m) :=
  (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) deg13_ratio_ge_req m)).trans
    (le_vonNeumannConstant
      (HolbrookDeformedQuadratic.pow_mem_vonNeumannRatios_three deg13_ratio_mem_vonNeumannRatios m))

/-- The certified bound `13837/10000` exceeds `689/500`. -/
theorem deg13_bound_lt_deg13_sharp_bound : (689 / 500 : ℝ) < 13837 / 10000 := by norm_num

/-- The degree-13 bound improves the bound `13443/10000` of `TridiskOcticRecord`. -/
theorem octic_bound_lt_deg13_bound : (13443/10000 : ℝ) < 689 / 500 := by norm_num

end TridiskDegree13Record
end OperatorTheoryNotes
