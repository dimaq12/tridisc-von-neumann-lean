import Mathlib
import OperatorTheoryNotes.AndoDilationTheorem

/-!
# Polynomials of square-zero operators

Let `A` be a bounded operator on a complex Hilbert space with `A² = 0` and `‖A‖ ≤ r`, `r ≥ 1`.
For every polynomial `q` with `|q| ≤ 1` on the closed unit disc, `‖q(A)‖ ≤ r`
(`norm_aeval_le_of_sq_eq_zero`); in particular `‖q(A)‖ ≤ max 1 ‖A‖`
(`norm_aeval_le_max_of_sq_eq_zero`).  Thus a model with `p(T)² = 0` cannot have its von Neumann
ratio increased by composing `p` with a self-map `q` of the disc (e.g. a Möbius map).

## Proof

* `q(A) = q(0) I + q'(0) A` since `A² = 0` (`aeval_eq_of_sq_eq_zero`).
* Schwarz–Pick in matrix form: for the `2 × 2` nilpotent contraction `N = [[0,0],[1,0]]`,
  `q(N) = [[a,0],[b,a]]` (`a = q(0)`, `b = q'(0)`), and von Neumann's inequality
  (the one-variable case of Andô's theorem, `AndoDilationTheorem.andoPair`) gives
  `|aα|² + |bα + aγ|² ≤ |α|² + |γ|²`, equivalently `|b| ≤ 1 - |a|²`
  (`schwarzPick_quadratic`).
* Decompose `x = y + z` with `y ∈ ker A`, `z ⊥ ker A`.  Then `A z ∈ ker A` (as `A² = 0`), so
  `q(A) x = (a y + b A z) + a z` is an orthogonal sum, and
  `‖q(A) x‖² ≤ (|a| ‖y‖ + |b| r ‖z‖)² + |a|² ‖z‖² ≤ ‖y‖² + r² ‖z‖² - |a|² (r² - 1) ‖z‖²
  ≤ r² ‖x‖²` by the quadratic inequality at `(α, γ) = (r ‖z‖, ‖y‖)`.
-/

open Polynomial

namespace OperatorTheoryNotes.SquareZeroSchwarzPick

open scoped ComplexConjugate

noncomputable section

/-- `q(X) = q(0) + q'(0) X` whenever `X² = 0`. -/
theorem aeval_eq_of_sq_eq_zero {A : Type*} [Ring A] [Algebra ℂ A] {X : A} (hX : X ^ 2 = 0)
    (q : ℂ[X]) : aeval X q = algebraMap ℂ A (q.coeff 0) + q.coeff 1 • X := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, hf, hg, coeff_add, coeff_add, map_add, add_smul]; abel
  | monomial k c =>
    rw [aeval_monomial]
    rcases k with _ | _ | k
    · simp [Finsupp.single_apply]
    · simp [Finsupp.single_apply, Algebra.smul_def]
    · have : X ^ (k + 2) = 0 := by rw [pow_add, hX, mul_zero]
      simp [this, Finsupp.single_apply]

/-- A unimodular `u` with `b u = |b|`. -/
theorem exists_unit_mul_eq_norm (b : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ b * u = (‖b‖ : ℂ) := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨1, by simp, by simp⟩
  · have hn : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
    refine ⟨conj b / ‖b‖, ?_, ?_⟩
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 hb)]
    · rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
      field_simp
      push_cast; ring

/-- The nilpotent `2 × 2` matrix `e₀ ↦ e₁`, `e₁ ↦ 0`. -/
def nil2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem nil2_mulVec (α γ : ℂ) : Matrix.mulVec nil2 ![α, γ] = ![0, α] := by
  ext i; fin_cases i <;> simp [nil2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem nil2_sq : nil2 ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nil2, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- `N = toEuclideanCLM nil2` is a contraction on `ℓ²(Fin 2)`. -/
theorem norm_toEuclideanCLM_nil2_le :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) nil2‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  obtain ⟨x, rfl⟩ : ∃ x : Fin 2 → ℂ, v = WithLp.toLp 2 x := ⟨WithLp.ofLp v, rfl⟩
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [Matrix.toEuclideanCLM_toLp, one_mul, hx, nil2_mulVec, EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp [Fin.sum_univ_two]

/-- **Schwarz–Pick, quadratic form.** If `|q| ≤ 1` on the closed unit disc, `a = q(0)`,
`b = q'(0)`, then `[[a,0],[b,a]]` is a contraction: `|aα|² + |bα + aγ|² ≤ |α|² + |γ|²`. -/
theorem schwarzPick_quadratic (q : ℂ[X]) (hq : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖q.eval z‖ ≤ 1) (α γ : ℂ) :
    ‖q.coeff 0 * α‖ ^ 2 + ‖q.coeff 1 * α + q.coeff 0 * γ‖ ^ 2 ≤ ‖α‖ ^ 2 + ‖γ‖ ^ 2 := by
  set N := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) nil2 with hN
  have hN2 : N ^ 2 = 0 := by
    rw [hN, ← map_pow, nil2_sq, map_zero]
  have hvN : ‖aeval N q‖ ≤ 1 := by
    have key := OperatorTheoryNotes.AndoDilationTheorem.andoPair (Commute.refl N)
      norm_toEuclideanCLM_nil2_le norm_toEuclideanCLM_nil2_le
      (Finset.range (q.natDegree + 1) ×ˢ {0}) (fun t => q.coeff t.1) (fun t => t.1)
      (fun t => t.2) 1 (by
        intro w₁ w₂ hw₁ _
        rw [Finset.sum_product]
        simp only [Finset.sum_singleton, pow_zero, mul_one]
        rw [← eval_eq_sum_range]
        exact hq w₁ hw₁)
    have e : aeval N q = ∑ t ∈ Finset.range (q.natDegree + 1) ×ˢ {0},
        q.coeff t.1 • (N ^ t.1 * N ^ t.2) := by
      rw [aeval_eq_sum_range, Finset.sum_product]
      simp only [Finset.sum_singleton, pow_zero, mul_one]
    rw [e]
    exact key
  set v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![α, γ] with hv
  have happ : aeval N q v = WithLp.toLp 2 ![q.coeff 0 * α, q.coeff 1 * α + q.coeff 0 * γ] := by
    rw [aeval_eq_of_sq_eq_zero hN2, Algebra.algebraMap_eq_smul_one]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, hv, hN, Matrix.toEuclideanCLM_toLp, nil2_mulVec]
    ext i; fin_cases i <;> simp; ring
  have h := (aeval N q).le_opNorm v
  rw [happ] at h
  have h' : ‖(WithLp.toLp 2 ![q.coeff 0 * α, q.coeff 1 * α + q.coeff 0 * γ] :
      EuclideanSpace ℂ (Fin 2))‖ ≤ ‖v‖ :=
    h.trans (mul_le_of_le_one_left (norm_nonneg _) hvN)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h' 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa [hv, Fin.sum_univ_two] using h2

/-- The real form: `(|b| α + |a| γ)² + |a|² α² ≤ α² + γ²` for `α, γ ≥ 0`. -/
theorem schwarzPick_real (q : ℂ[X]) (hq : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖q.eval z‖ ≤ 1) {α γ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) :
    (‖q.coeff 1‖ * α + ‖q.coeff 0‖ * γ) ^ 2 + ‖q.coeff 0‖ ^ 2 * α ^ 2 ≤ α ^ 2 + γ ^ 2 := by
  obtain ⟨u, hu, hbu⟩ := exists_unit_mul_eq_norm (q.coeff 1)
  obtain ⟨w, hw, haw⟩ := exists_unit_mul_eq_norm (q.coeff 0)
  have h := schwarzPick_quadratic q hq ((α : ℂ) * u) ((γ : ℂ) * w)
  have e : q.coeff 1 * ((α : ℂ) * u) + q.coeff 0 * ((γ : ℂ) * w)
      = ((‖q.coeff 1‖ * α + ‖q.coeff 0‖ * γ : ℝ) : ℂ) := by
    push_cast
    linear_combination (α : ℂ) * hbu + (γ : ℂ) * haw
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα, Real.norm_of_nonneg hγ, hu,
    hw, mul_one] at h
  nlinarith [h]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Square-zero operators.** If `A² = 0`, `‖A‖ ≤ r` and `r ≥ 1`, then `‖q(A)‖ ≤ r` for every
polynomial `q` with `|q| ≤ 1` on the closed unit disc. -/
theorem norm_aeval_le_of_sq_eq_zero {A : H →L[ℂ] H} (hA2 : A ^ 2 = 0) {r : ℝ} (hr : 1 ≤ r)
    (hAr : ‖A‖ ≤ r) (q : ℂ[X]) (hq : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖q.eval z‖ ≤ 1) :
    ‖aeval A q‖ ≤ r := by
  set a := q.coeff 0
  set b := q.coeff 1
  have hr0 : 0 ≤ r := by linarith
  rw [aeval_eq_of_sq_eq_zero hA2]
  refine ContinuousLinearMap.opNorm_le_bound _ hr0 fun x => ?_
  set K : Submodule ℂ H := LinearMap.ker (A : H →ₗ[ℂ] H) with hK
  have hKc : IsClosed (K : Set H) := A.isClosed_ker
  have : CompleteSpace K := hKc.completeSpace_coe
  obtain ⟨y, hy, z, hz, rfl⟩ := K.exists_add_mem_mem_orthogonal x
  have hAy : A y = 0 := hy
  have hAz : A (A z) = 0 := by
    have := congrArg (fun T : H →L[ℂ] H => T z) hA2
    simpa [sq] using this
  have hAzK : A z ∈ K := hAz
  have happ : (algebraMap ℂ (H →L[ℂ] H) a + b • A) (y + z) = (a • y + b • A z) + a • z := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, map_add, hAy, smul_zero, add_zero]
    abel
  have hu : a • y + b • A z ∈ K := K.add_mem (K.smul_mem a hy) (K.smul_mem b hAzK)
  have hw : a • z ∈ Kᗮ := Kᗮ.smul_mem a hz
  have horth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (K.inner_right_of_mem_orthogonal hu hw)
  have hx := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (K.inner_right_of_mem_orthogonal hy hz)
  have hu_le : ‖a • y + b • A z‖ ≤ ‖a‖ * ‖y‖ + ‖b‖ * (r * ‖z‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    gcongr
    exact (A.le_opNorm z).trans (by gcongr)
  have hw_eq : ‖a • z‖ = ‖a‖ * ‖z‖ := norm_smul _ _
  have hSP := schwarzPick_real q hq (α := r * ‖z‖) (γ := ‖y‖) (by positivity) (norm_nonneg _)
  rw [happ]
  have hsq : ‖(a • y + b • A z) + a • z‖ ^ 2 ≤ (r * ‖y + z‖) ^ 2 := by
    have e1 : ‖(a • y + b • A z) + a • z‖ ^ 2 = ‖a • y + b • A z‖ ^ 2 + ‖a • z‖ ^ 2 := by
      rw [sq, sq, sq, horth]
    have e2 : ‖y + z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by rw [sq, sq, sq, hx]
    rw [e1, mul_pow, e2, hw_eq]
    have h1 : ‖a • y + b • A z‖ ^ 2 ≤ (‖a‖ * ‖y‖ + ‖b‖ * (r * ‖z‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hu_le 2
    have hr2 : 0 ≤ r ^ 2 - 1 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖z‖)) hr2,
      mul_nonneg (sq_nonneg ‖y‖) hr2]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- `‖q(A)‖ ≤ max 1 ‖A‖` for every square-zero `A` and every `q` with `|q| ≤ 1` on the closed
unit disc. -/
theorem norm_aeval_le_max_of_sq_eq_zero {A : H →L[ℂ] H} (hA2 : A ^ 2 = 0) (q : ℂ[X])
    (hq : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖q.eval z‖ ≤ 1) : ‖aeval A q‖ ≤ max 1 ‖A‖ :=
  norm_aeval_le_of_sq_eq_zero hA2 (le_max_left _ _) (le_max_right _ _) q hq

end

end OperatorTheoryNotes.SquareZeroSchwarzPick
