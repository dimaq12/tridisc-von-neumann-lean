import Mathlib

/-!
# Polydisc von Neumann inequality: Varopoulos–Kaijser, Holbrook, and a tensor tower

For a commuting `d`-tuple `T` of contractions on a Hilbert space and a polynomial `p` in `d`
variables, von Neumann's inequality `‖p(T)‖ ≤ sup_{𝔻̄^d} |p|` holds for `d = 1` (von Neumann)
and `d = 2` (Andô) and fails for `d = 3` (Varopoulos, Kaijser–Varopoulos, Crabb–Davie).
This file records the following finite-dimensional, fully explicit facts.

* `isGreatest_norm_vkPoly`: for `p_VK = z₁² + z₂² + z₃² - 2z₁z₂ - 2z₂z₃ - 2z₁z₃`,
  `sup_{𝔻̄³} |p_VK| = 5`, attained at `(1, 1, -1)`.  The bound on the torus is an exact
  polynomial certificate (`torus_real_certificate`); the extension to the closed polydisc uses
  the maximum modulus principle in each variable.
* `holbrook_six_fifths`: Holbrook's three commuting contractions on `ℂ⁴`
  (`T_k x = ⟪x, e⟫ f_k + ⟪x, f_k⟫ h`, `⟪f_i, f_j⟫ = -1/2`) satisfy `‖p_VK(T)‖ = 6`.
  (The Kaijser–Varopoulos `5 × 5` example only gives `3√3`.)
* `vonNeumannConstant d`: the constant `C(d) = sup ‖p(T)‖ / sup_{𝔻̄^d} |p|` over commuting
  contractions on finite-dimensional spaces, valued in `[0, ∞]`.  It is supermultiplicative,
  `C(d₁) C(d₂) ≤ C(d₁ + d₂)` (`vonNeumannConstant_mul_le`, via Kronecker products), monotone,
  and `C(3m) ≥ (6/5)^m` (`six_fifths_pow_le_vonNeumannConstant`), so `C(d) → ∞`
  (`tendsto_vonNeumannConstant`).  That `C(d) → ∞` is classical (Varopoulos); the tensor
  argument is elementary.  Whether `C(3) < ∞` remains OPEN and is not addressed here.
* `vecNorm_polyEval_X_mul_le`: the finite-dimensional cone condition
  `M_{z_i}^* L M_{z_i} ≤ L` for the Gram operator `L_{T,ξ}` of a commuting contractive tuple
  (the easy half of the convex description of the Schur–Agler norm of Hartz–Wang,
  arXiv:2602.14047).  The converse half of that description (every `L` in the cone comes from a
  tuple) is infinite-dimensional and is not formalized.

Contractions are matrices with `1 - Aᴴ A` positive semidefinite; `isContraction_iff`
identifies this with `‖A x‖ ≤ ‖x‖`.
-/

namespace OperatorTheoryNotes
namespace PolydiskSchurAglerAndHolbrook

section Polydisk

/-- The Varopoulos–Kaijser quadratic `z₁² + z₂² + z₃² - 2z₁z₂ - 2z₂z₃ - 2z₁z₃`. -/
def vkPoly (z₁ z₂ z₃ : ℂ) : ℂ :=
  z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 - 2 * z₁ * z₂ - 2 * z₂ * z₃ - 2 * z₁ * z₃

/-- Real-coordinate certificate on the two-torus: if `u = a + ib` and `v = c + id` are unimodular,
then `|u² + v² + 1 - 2uv - 2u - 2v|² ≤ 25`. -/
theorem torus_real_certificate (a b c d : ℝ) (h₁ : a ^ 2 + b ^ 2 = 1) (h₂ : c ^ 2 + d ^ 2 = 1) :
    (a ^ 2 - b ^ 2 + (c ^ 2 - d ^ 2) + 1 - 2 * (a * c - b * d) - 2 * a - 2 * c) ^ 2
      + (2 * a * b + 2 * c * d - 2 * (a * d + b * c) - 2 * b - 2 * d) ^ 2 ≤ 25 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = a + c := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (a + c) ^ 2 + (b + d) ^ 2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = a * c - b * d := ⟨_, rfl⟩
  have key₁ : 25 - ((a ^ 2 - b ^ 2 + (c ^ 2 - d ^ 2) + 1 - 2 * (a * c - b * d) - 2 * a - 2 * c) ^ 2
      + (2 * a * b + 2 * c * d - 2 * (a * d + b * c) - 2 * b - 2 * d) ^ 2)
      = 8 + 4 * t - t ^ 2 + 2 * (4 - t) * p + 4 * (t - 3) * σ := by
    rw [hσ, ht, hp]
    linear_combination (2 * (5 * a * c + 3 * b * d + 2 * c ^ 2 - 8 * c - 5)) * h₁
      + (2 * (5 * a * c - 8 * a - 2 * b ^ 2 + 3 * b * d - 3)) * h₂
  have key₂ : 2 * σ ^ 2 = t * (1 + p) := by
    rw [hσ, ht, hp]
    linear_combination (-a * c + b * d - 2 * c ^ 2 + 1) * h₁ + (-a * c + 2 * b ^ 2 + b * d - 1) * h₂
  have hσt : σ ^ 2 ≤ t := by rw [hσ, ht]; nlinarith [sq_nonneg (b + d)]
  have ht4 : t ≤ 4 := by rw [ht]; nlinarith [sq_nonneg (a - c), sq_nonneg (b - d)]
  have hp1 : -1 ≤ p := by rw [hp]; nlinarith [sq_nonneg (a + c), sq_nonneg (b - d)]
  have ht0 : 0 ≤ t := le_trans (sq_nonneg σ) hσt
  suffices hF : 0 ≤ 8 + 4 * t - t ^ 2 + 2 * (4 - t) * p + 4 * (t - 3) * σ by linarith
  rcases ht0.lt_or_eq with htpos | ht0'
  · have hprod : (16 - 3 * t) * t * (8 + 4 * t - t ^ 2 + 2 * (4 - t) * p + 4 * (t - 3) * σ)
        = (16 - 3 * t) * t * (t - σ ^ 2) + ((16 - 3 * t) * σ + 2 * t * (t - 3)) ^ 2
          + t ^ 2 * (4 - t) * (11 + t) := by
      linear_combination (-(16 - 3 * t) * 2 * (4 - t)) * key₂
    have hpos : 0 < (16 - 3 * t) * t := mul_pos (by linarith) htpos
    have hrhs : 0 ≤ (16 - 3 * t) * t * (t - σ ^ 2) + ((16 - 3 * t) * σ + 2 * t * (t - 3)) ^ 2
        + t ^ 2 * (4 - t) * (11 + t) := by
      have h1 : 0 ≤ (16 - 3 * t) * t * (t - σ ^ 2) := mul_nonneg hpos.le (by linarith)
      have h2 : 0 ≤ t ^ 2 * (4 - t) * (11 + t) :=
        mul_nonneg (mul_nonneg (sq_nonneg t) (by linarith)) (by linarith)
      exact add_nonneg (add_nonneg h1 (sq_nonneg _)) h2
    rw [← hprod] at hrhs
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg hpos hneg
    linarith
  · have hσ2 : σ ^ 2 = 0 := le_antisymm (ht0' ▸ hσt) (sq_nonneg σ)
    have hσ0 : σ = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hσ2
    rw [← ht0', hσ0]
    linarith


/-- On the two-torus, `|u² + v² + 1 - 2uv - 2u - 2v| ≤ 5`. -/
theorem norm_dehomogenized_le_five (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u ^ 2 + v ^ 2 + 1 - 2 * u * v - 2 * u - 2 * v‖ ≤ 5 := by
  have hu' : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u; rw [hu, Complex.normSq_apply] at this; nlinarith
  have hv' : v.re ^ 2 + v.im ^ 2 = 1 := by
    have := Complex.sq_norm v; rw [hv, Complex.normSq_apply] at this; nlinarith
  set w := u ^ 2 + v ^ 2 + 1 - 2 * u * v - 2 * u - 2 * v with hw
  have hre : w.re = u.re ^ 2 - u.im ^ 2 + (v.re ^ 2 - v.im ^ 2) + 1
      - 2 * (u.re * v.re - u.im * v.im) - 2 * u.re - 2 * v.re := by
    simp [hw, pow_two]; ring
  have him : w.im = 2 * u.re * u.im + 2 * v.re * v.im - 2 * (u.re * v.im + u.im * v.re)
      - 2 * u.im - 2 * v.im := by
    simp [hw, pow_two]; ring
  have hsq : ‖w‖ ^ 2 ≤ 5 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have := torus_real_certificate u.re u.im v.re v.im hu' hv'
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hsq

/-- On the three-torus, `|p_VK(z)| ≤ 5`. -/
theorem norm_vkPoly_le_five_of_torus (z₁ z₂ z₃ : ℂ) (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1)
    (h₃ : ‖z₃‖ = 1) : ‖vkPoly z₁ z₂ z₃‖ ≤ 5 := by
  have hz₃ : z₃ ≠ 0 := by rintro rfl; simp at h₃
  have hfac : vkPoly z₁ z₂ z₃ = z₃ ^ 2 * ((z₁ / z₃) ^ 2 + (z₂ / z₃) ^ 2 + 1
      - 2 * (z₁ / z₃) * (z₂ / z₃) - 2 * (z₁ / z₃) - 2 * (z₂ / z₃)) := by
    unfold vkPoly; field_simp; ring
  rw [hfac, norm_mul, norm_pow, h₃, one_pow, one_mul]
  exact norm_dehomogenized_le_five _ _ (by rw [norm_div, h₁, h₃, div_one])
    (by rw [norm_div, h₂, h₃, div_one])

/-- Maximum modulus on the closed unit disc, in the form used below. -/
theorem norm_le_of_norm_le_on_circle {f : ℂ → ℂ} (hf : Differentiable ℂ f) {M : ℝ}
    (h : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖f ζ‖ ≤ M) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : ‖f ζ‖ ≤ M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
    Metric.isBounded_ball hf.diffContOnCl (fun z hz => ?_) ?_
  · rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hz
    exact h z hz
  · rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]; exact hζ

/-- `|p_VK| ≤ 5` on the closed tridisc. -/
theorem norm_vkPoly_le_five (z₁ z₂ z₃ : ℂ) (h₁ : ‖z₁‖ ≤ 1) (h₂ : ‖z₂‖ ≤ 1) (h₃ : ‖z₃‖ ≤ 1) :
    ‖vkPoly z₁ z₂ z₃‖ ≤ 5 := by
  have hd : ∀ (a b : ℂ), Differentiable ℂ (fun ζ => vkPoly ζ a b) ∧
      Differentiable ℂ (fun ζ => vkPoly a ζ b) ∧ Differentiable ℂ (fun ζ => vkPoly a b ζ) := by
    intro a b; unfold vkPoly; refine ⟨?_, ?_, ?_⟩ <;> fun_prop
  -- step 1: `z₃` in the disc
  have s₁ : ∀ a b c : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ ≤ 1 → ‖vkPoly a b c‖ ≤ 5 :=
    fun a b c ha hb hc => norm_le_of_norm_le_on_circle (hd a b).2.2
      (fun ζ hζ => norm_vkPoly_le_five_of_torus a b ζ ha hb hζ) hc
  have s₂ : ∀ a b c : ℂ, ‖a‖ = 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ‖vkPoly a b c‖ ≤ 5 :=
    fun a b c ha hb hc => norm_le_of_norm_le_on_circle (hd a c).2.1
      (fun ζ hζ => s₁ a ζ c ha hζ hc) hb
  exact norm_le_of_norm_le_on_circle (hd z₂ z₃).1 (fun ζ hζ => s₂ ζ z₂ z₃ hζ h₂ h₃) h₁

theorem vkPoly_one_one_neg_one : vkPoly 1 1 (-1) = 5 := by unfold vkPoly; norm_num

/-- **Varopoulos–Kaijser.** The supremum of `|p_VK|` over the closed tridisc equals `5`
and is attained at `(1, 1, -1)`. -/
theorem isGreatest_norm_vkPoly :
    IsGreatest {r : ℝ | ∃ z₁ z₂ z₃ : ℂ, ‖z₁‖ ≤ 1 ∧ ‖z₂‖ ≤ 1 ∧ ‖z₃‖ ≤ 1 ∧
      r = ‖vkPoly z₁ z₂ z₃‖} 5 := by
  refine ⟨⟨1, 1, -1, by simp, by simp, by simp, by rw [vkPoly_one_one_neg_one]; norm_num⟩, ?_⟩
  rintro r ⟨z₁, z₂, z₃, h₁, h₂, h₃, rfl⟩
  exact norm_vkPoly_le_five z₁ z₂ z₃ h₁ h₂ h₃

end Polydisk
/-! ## Contractions on `ℂⁿ` and their Kronecker products -/

section Contraction

open Matrix
open scoped Kronecker ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Euclidean norm of a coordinate vector `x : ι → ℂ`. -/
noncomputable def vecNorm (x : ι → ℂ) : ℝ := Real.sqrt (∑ a, ‖x a‖ ^ 2)

omit [DecidableEq ι] in
theorem vecNorm_eq_norm (x : ι → ℂ) :
    vecNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ := by
  simp [vecNorm, EuclideanSpace.norm_eq]

omit [DecidableEq ι] in
theorem vecNorm_nonneg (x : ι → ℂ) : 0 ≤ vecNorm x := Real.sqrt_nonneg _

/-- A matrix is a contraction on `ℓ²(ι)` iff `1 - Aᴴ A` is positive semidefinite;
see `isContraction_iff` for the norm formulation. -/
def IsContraction (A : Matrix ι ι ℂ) : Prop := (1 - Aᴴ * A).PosSemidef

omit [DecidableEq ι] in
theorem star_dotProduct_self (x : ι → ℂ) :
    star x ⬝ᵥ x = ((∑ a, ‖x a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

theorem quadratic_defect (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ ((1 - Aᴴ * A) *ᵥ x)
      = ((∑ a, ‖x a‖ ^ 2 - ∑ a, ‖(A *ᵥ x) a‖ ^ 2 : ℝ) : ℂ) := by
  rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec,
    ← star_mulVec, star_dotProduct_self, star_dotProduct_self]
  push_cast; ring

/-- The positive-semidefinite definition of a contraction agrees with the norm one. -/
theorem isContraction_iff (A : Matrix ι ι ℂ) :
    IsContraction A ↔ ∀ x : ι → ℂ, ∑ a, ‖(A *ᵥ x) a‖ ^ 2 ≤ ∑ a, ‖x a‖ ^ 2 := by
  constructor
  · intro h x
    have := h.dotProduct_mulVec_nonneg x
    rw [quadratic_defect, Complex.zero_le_real] at this
    linarith
  · intro h
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · simp [IsHermitian, conjTranspose_sub, conjTranspose_mul]
    · rw [quadratic_defect, Complex.zero_le_real]; linarith [h x]

theorem IsContraction.vecNorm_le {A : Matrix ι ι ℂ} (hA : IsContraction A) (x : ι → ℂ) :
    vecNorm (A *ᵥ x) ≤ vecNorm x :=
  Real.sqrt_le_sqrt ((isContraction_iff A).mp hA x)

omit [Fintype ι] [Fintype κ] in
theorem sub_kronecker_one (X : Matrix ι ι ℂ) :
    (1 - X) ⊗ₖ (1 : Matrix κ κ ℂ) = 1 - X ⊗ₖ (1 : Matrix κ κ ℂ) := by
  rw [eq_sub_iff_add_eq, ← add_kronecker, sub_add_cancel, one_kronecker_one]

omit [Fintype ι] [Fintype κ] in
theorem one_kronecker_sub (X : Matrix κ κ ℂ) :
    (1 : Matrix ι ι ℂ) ⊗ₖ (1 - X) = 1 - (1 : Matrix ι ι ℂ) ⊗ₖ X := by
  rw [eq_sub_iff_add_eq, ← kronecker_add, sub_add_cancel, one_kronecker_one]

theorem IsContraction.kronecker_one {A : Matrix ι ι ℂ} (hA : IsContraction A) :
    IsContraction (A ⊗ₖ (1 : Matrix κ κ ℂ)) := by
  unfold IsContraction at *
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul,
    ← sub_kronecker_one]
  exact hA.kronecker PosSemidef.one

theorem IsContraction.one_kronecker {B : Matrix κ κ ℂ} (hB : IsContraction B) :
    IsContraction ((1 : Matrix ι ι ℂ) ⊗ₖ B) := by
  unfold IsContraction at *
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul,
    ← one_kronecker_sub]
  exact PosSemidef.one.kronecker hB

omit [DecidableEq ι] [DecidableEq κ] in
/-- Elementary tensors: `(A ⊗ B)(x ⊗ y) = Ax ⊗ By`. -/
theorem kronecker_mulVec_tmul (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (x : ι → ℂ) (y : κ → ℂ) :
    (A ⊗ₖ B) *ᵥ (fun ab : ι × κ => x ab.1 * y ab.2)
      = fun ab => (A *ᵥ x) ab.1 * (B *ᵥ y) ab.2 := by
  funext ab
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring

omit [DecidableEq ι] [DecidableEq κ] in
theorem vecNorm_tmul (x : ι → ℂ) (y : κ → ℂ) :
    vecNorm (fun ab : ι × κ => x ab.1 * y ab.2) = vecNorm x * vecNorm y := by
  unfold vecNorm
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  simp only [norm_mul, mul_pow]

end Contraction

/-! ## Evaluation of polynomials at commuting matrix tuples -/

section PolyEval

open Matrix MvPolynomial
open scoped IsMulCommutative

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : Type*}

/-- Pairwise commuting family of matrices. -/
def PairwiseCommute (T : σ → Matrix ι ι ℂ) : Prop := ∀ i j, Commute (T i) (T j)

omit [DecidableEq ι] in
theorem PairwiseCommute.range_pairwise {T : σ → Matrix ι ι ℂ} (h : PairwiseCommute T) :
    (Set.range T).Pairwise Commute := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact h i j

/-- The evaluation homomorphism `p ↦ p(T)` of a commuting tuple, valued in the
(commutative) subalgebra generated by `T`. -/
noncomputable def polyEvalHom {T : σ → Matrix ι ι ℂ} (h : PairwiseCommute T) :
    MvPolynomial σ ℂ →ₐ[ℂ] Matrix ι ι ℂ :=
  haveI : IsMulCommutative (Algebra.adjoin ℂ (Set.range T)) :=
    Algebra.isMulCommutative_adjoin ℂ h.range_pairwise
  (Algebra.adjoin ℂ (Set.range T)).val.comp
    (MvPolynomial.aeval fun i => (⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
      Algebra.adjoin ℂ (Set.range T)))

/-- `p(T)` for a commuting tuple `T` (and `0` for a non-commuting family). -/
noncomputable def polyEval (T : σ → Matrix ι ι ℂ) (p : MvPolynomial σ ℂ) : Matrix ι ι ℂ := by
  classical
  exact if h : PairwiseCommute T then polyEvalHom h p else 0

variable {T : σ → Matrix ι ι ℂ}

theorem polyEval_eq (h : PairwiseCommute T) (p : MvPolynomial σ ℂ) :
    polyEval T p = polyEvalHom h p := by
  simp [polyEval, h]

theorem polyEvalHom_X (h : PairwiseCommute T) (i : σ) : polyEvalHom h (X i) = T i := by
  simp [polyEvalHom]

theorem polyEval_mul (h : PairwiseCommute T) (p q : MvPolynomial σ ℂ) :
    polyEval T (p * q) = polyEval T p * polyEval T q := by
  simp only [polyEval_eq h, map_mul]

theorem polyEval_add (h : PairwiseCommute T) (p q : MvPolynomial σ ℂ) :
    polyEval T (p + q) = polyEval T p + polyEval T q := by
  simp only [polyEval_eq h, map_add]

theorem polyEval_C (h : PairwiseCommute T) (c : ℂ) :
    polyEval T (C c) = algebraMap ℂ (Matrix ι ι ℂ) c := by
  rw [polyEval_eq h, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]

theorem polyEval_X (h : PairwiseCommute T) (i : σ) : polyEval T (X i) = T i := by
  rw [polyEval_eq h, polyEvalHom_X]

theorem polyEval_C_mul (h : PairwiseCommute T) (c : ℂ) (p : MvPolynomial σ ℂ) :
    polyEval T (C c * p) = c • polyEval T p := by
  rw [polyEval_mul h, polyEval_C h, Algebra.smul_def]

/-- Naturality of `p ↦ p(T)` under unital ring homomorphisms commuting with scalars. -/
theorem polyEval_comp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : Matrix ι ι ℂ → Matrix κ κ ℂ) (h : PairwiseCommute T) (h' : PairwiseCommute (f ∘ T))
    (hC : ∀ c : ℂ, f (algebraMap ℂ _ c) = algebraMap ℂ _ c)
    (hadd : ∀ A B, f (A + B) = f A + f B) (hmul : ∀ A B, f (A * B) = f A * f B)
    (p : MvPolynomial σ ℂ) : polyEval (f ∘ T) p = f (polyEval T p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [polyEval_C h', polyEval_C h, hC]
  | add p q hp hq => rw [polyEval_add h', polyEval_add h, hadd, hp, hq]
  | mul_X p i hp =>
    rw [polyEval_mul h', polyEval_mul h, hmul, hp, polyEval_X h', polyEval_X h]; rfl

omit [DecidableEq ι] in
theorem PairwiseCommute.comp {τ : Type*} (h : PairwiseCommute T) (g : τ → σ) :
    PairwiseCommute (T ∘ g) := fun i j => h (g i) (g j)

/-- Renaming variables: `(p ∘ g)(T) = p(T ∘ g)`. -/
theorem polyEval_rename {τ : Type*} (h : PairwiseCommute T) (g : τ → σ)
    (p : MvPolynomial τ ℂ) : polyEval T (rename g p) = polyEval (T ∘ g) p := by
  rw [polyEval_eq h, polyEval_eq (h.comp g)]
  induction p using MvPolynomial.induction_on with
  | C c => simp only [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, rename_X, hp, polyEvalHom_X]; rfl

end PolyEval

/-! ## Holbrook's three commuting `4 × 4` contractions -/

section Holbrook

open Matrix MvPolynomial
open scoped ComplexOrder

/-- `√3` as a complex number. -/
noncomputable abbrev sqrtThree : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)

theorem sqrtThree_mul_self : sqrtThree * sqrtThree = 3 := by
  rw [sqrtThree, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem star_sqrtThree : star sqrtThree = sqrtThree := by
  rw [sqrtThree, Complex.star_def, Complex.conj_ofReal]

theorem sqrtThree_sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [pow_two]; exact sqrtThree_mul_self

/-- The vector `e = e₀`. -/
def holbrookE : Fin 4 → ℂ := ![1, 0, 0, 0]

/-- The vector `h = e₃`. -/
def holbrookH : Fin 4 → ℂ := ![0, 0, 0, 1]

theorem star_holbrookE : star holbrookE = holbrookE := by
  funext a; fin_cases a <;> simp [holbrookE]

/-- Three unit vectors in `span {e₁, e₂}` at mutual angle `2π/3`. -/
noncomputable def holbrookF : Fin 3 → Fin 4 → ℂ :=
  ![![0, 1, 0, 0], ![0, -1 / 2, sqrtThree / 2, 0], ![0, -1 / 2, -sqrtThree / 2, 0]]

/-- Holbrook's operators `T_k x = ⟪x, e⟫ f_k + ⟪x, f_k⟫ h`. -/
noncomputable def holbrook (k : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  vecMulVec (holbrookF k) (star holbrookE) + vecMulVec holbrookH (star (holbrookF k))

/-- Gram matrix of the `f_k`: `⟪f_j, f_i⟫ = 1` if `i = j` and `-1/2` otherwise. -/
theorem holbrookF_gram (i j : Fin 3) :
    star (holbrookF i) ⬝ᵥ holbrookF j = if i = j then 1 else -1 / 2 := by
  fin_cases i <;> fin_cases j <;>
    simp [holbrookF, dotProduct, Fin.sum_univ_four, map_ofNat] <;>
    ring_nf <;> simp only [sqrtThree_sq] <;> norm_num

theorem holbrookE_orth (k : Fin 3) : star holbrookE ⬝ᵥ holbrookF k = 0 := by
  fin_cases k <;> simp [holbrookE, holbrookF, dotProduct, Fin.sum_univ_four]

theorem holbrookF_orth_H (k : Fin 3) : star (holbrookF k) ⬝ᵥ holbrookH = 0 := by
  fin_cases k <;> simp [holbrookH, holbrookF, dotProduct, Fin.sum_univ_four]

theorem holbrookH_orth_F (k : Fin 3) : star holbrookH ⬝ᵥ holbrookF k = 0 := by
  fin_cases k <;> simp [holbrookH, holbrookF, dotProduct, Fin.sum_univ_four]

theorem holbrookE_orth_H : star holbrookE ⬝ᵥ holbrookH = 0 := by
  simp [holbrookE, holbrookH, dotProduct, Fin.sum_univ_four]

theorem holbrookF_orth_E (k : Fin 3) : star (holbrookF k) ⬝ᵥ holbrookE = 0 := by
  fin_cases k <;> simp [holbrookE, holbrookF, dotProduct, Fin.sum_univ_four]

theorem holbrookE_norm : star holbrookE ⬝ᵥ holbrookE = 1 := by
  simp [holbrookE, dotProduct, Fin.sum_univ_four]

theorem holbrookH_norm : star holbrookH ⬝ᵥ holbrookH = 1 := by
  simp [holbrookH, dotProduct, Fin.sum_univ_four]

theorem rankOne_mul (a b c d : Fin 4 → ℂ) :
    vecMulVec a (star b) * vecMulVec c (star d) = (star b ⬝ᵥ c) • vecMulVec a (star d) := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]

/-- `T_i T_j = ⟪f_j, f_i⟫ h ⊗ e*`. -/
theorem holbrook_mul (i j : Fin 3) :
    holbrook i * holbrook j
      = (star (holbrookF i) ⬝ᵥ holbrookF j) • vecMulVec holbrookH (star holbrookE) := by
  simp only [holbrook, add_mul, mul_add, rankOne_mul, holbrookE_orth, holbrookE_orth_H,
    holbrookF_orth_H, zero_smul, zero_add, add_zero]

theorem holbrook_commute (i j : Fin 3) : Commute (holbrook i) (holbrook j) := by
  unfold Commute SemiconjBy
  rw [holbrook_mul, holbrook_mul, holbrookF_gram, holbrookF_gram]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

theorem holbrook_pairwiseCommute : PairwiseCommute holbrook := holbrook_commute

/-- Each `T_k` is a contraction: `1 - T_kᴴ T_k` is the orthogonal projection onto
`{e, f_k}^⊥`. -/
theorem holbrook_isContraction (k : Fin 3) : IsContraction (holbrook k) := by
  set E := vecMulVec holbrookE (star holbrookE) with hE
  set F := vecMulVec (holbrookF k) (star (holbrookF k)) with hF
  have hTT : (holbrook k)ᴴ * holbrook k = E + F := by
    simp only [holbrook, conjTranspose_add, conjTranspose_vecMulVec, star_star, add_mul,
      mul_add, rankOne_mul, holbrookF_orth_H, holbrookH_orth_F,
      holbrookF_gram, holbrookH_norm, ite_true, zero_smul, add_zero, zero_add, one_smul, hE, hF]
  have hEE : E * E = E := by rw [hE, rankOne_mul, holbrookE_norm, one_smul]
  have hFF : F * F = F := by rw [hF, rankOne_mul, holbrookF_gram]; simp
  have hEF : E * F = 0 := by rw [hE, hF, rankOne_mul, holbrookE_orth, zero_smul]
  have hFE : F * E = 0 := by rw [hE, hF, rankOne_mul, holbrookF_orth_E, zero_smul]
  have hEh : Eᴴ = E := by rw [hE, conjTranspose_vecMulVec, star_star]
  have hFh : Fᴴ = F := by rw [hF, conjTranspose_vecMulVec, star_star]
  have hP : 1 - (holbrook k)ᴴ * holbrook k = (1 - E - F)ᴴ * (1 - E - F) := by
    rw [hTT, conjTranspose_sub, conjTranspose_sub, conjTranspose_one, hEh, hFh]
    simp only [sub_mul, mul_sub, one_mul, mul_one, hEE, hFF, hEF, hFE]
    abel
  unfold IsContraction
  rw [hP]
  exact posSemidef_conjTranspose_mul_self _

/-- The Varopoulos–Kaijser polynomial as an element of `ℂ[z₀, z₁, z₂]`. -/
noncomputable def vkMvPoly : MvPolynomial (Fin 3) ℂ :=
  X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - 2 * X 0 * X 1 - 2 * X 1 * X 2 - 2 * X 0 * X 2

theorem eval_vkMvPoly (z : Fin 3 → ℂ) : eval z vkMvPoly = vkPoly (z 0) (z 1) (z 2) := by
  simp [vkMvPoly, vkPoly]

/-- `p_VK(T₁, T₂, T₃) = 6 h ⊗ e*`. -/
theorem polyEval_holbrook_vk :
    polyEval holbrook vkMvPoly = (6 : ℂ) • vecMulVec holbrookH (star holbrookE) := by
  rw [polyEval_eq holbrook_pairwiseCommute]
  simp only [vkMvPoly, map_sub, map_add, map_mul, map_ofNat,
    polyEvalHom_X, pow_two, mul_assoc]
  simp only [holbrook_mul, holbrookF_gram]
  simp only [two_mul, ite_true, Fin.reduceEq, ite_false]
  module

theorem polyEval_holbrook_vk_mulVec (x : Fin 4 → ℂ) :
    polyEval holbrook vkMvPoly *ᵥ x = (6 * x 0) • holbrookH := by
  rw [polyEval_holbrook_vk, star_holbrookE]
  funext a
  fin_cases a <;> simp [mulVec, dotProduct, holbrookE, holbrookH,
    Fin.sum_univ_four]

theorem vecNorm_smul_holbrookH (c : ℂ) : vecNorm (c • holbrookH) = ‖c‖ := by
  simp [vecNorm, holbrookH, Fin.sum_univ_four]

theorem vecNorm_holbrookE : vecNorm holbrookE = 1 := by
  simp [vecNorm, holbrookE, Fin.sum_univ_four]

theorem norm_coord_le_vecNorm {ι : Type*} [Fintype ι] (x : ι → ℂ) (a : ι) :
    ‖x a‖ ≤ vecNorm x := by
  rw [vecNorm, ← Real.sqrt_sq (norm_nonneg (x a))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun b => ‖x b‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a))

/-- **Holbrook (2001).** The three Holbrook matrices on `ℂ⁴` are pairwise commuting
contractions with `‖p_VK(T)‖ = 6`, while `sup_{𝔻̄³} |p_VK| = 5`. -/
theorem holbrook_six_fifths :
    PairwiseCommute holbrook ∧ (∀ k, IsContraction (holbrook k)) ∧
    (∀ x : Fin 4 → ℂ, vecNorm (polyEval holbrook vkMvPoly *ᵥ x) ≤ 6 * vecNorm x) ∧
    vecNorm (polyEval holbrook vkMvPoly *ᵥ holbrookE) = 6 ∧ vecNorm holbrookE = 1 ∧
    (∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖eval z vkMvPoly‖ ≤ 5) := by
  refine ⟨holbrook_pairwiseCommute, holbrook_isContraction, fun x => ?_, ?_, vecNorm_holbrookE,
    fun z hz => ?_⟩
  · rw [polyEval_holbrook_vk_mulVec, vecNorm_smul_holbrookH, norm_mul]
    have := norm_coord_le_vecNorm x 0
    norm_num
    linarith
  · rw [polyEval_holbrook_vk_mulVec, vecNorm_smul_holbrookH]
    simp [holbrookE]
  · rw [eval_vkMvPoly]; exact norm_vkPoly_le_five _ _ _ (hz 0) (hz 1) (hz 2)

end Holbrook

/-! ## The multivariate von Neumann constant and its tensor tower -/

section VonNeumannConstant

open Matrix MvPolynomial Filter
open scoped Kronecker ENNReal Topology ComplexOrder

/-- The set of values `‖p(T) x‖` with `T` a commuting `d`-tuple of contractions on some `ℂⁿ`,
`p` a polynomial with `sup_{𝔻̄^d} |p| ≤ 1`, and `‖x‖ ≤ 1`. -/
def vonNeumannRatios (d : ℕ) : Set ℝ :=
  {r | ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (T : Fin d → Matrix ι ι ℂ)
      (p : MvPolynomial (Fin d) ℂ) (x : ι → ℂ),
      PairwiseCommute T ∧ (∀ i, IsContraction (T i)) ∧
      (∀ z : Fin d → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖eval z p‖ ≤ 1) ∧
      vecNorm x ≤ 1 ∧ r = vecNorm (polyEval T p *ᵥ x)}

/-- The (finite-dimensional) von Neumann constant
`C(d) = sup ‖p(T)‖ / sup_{𝔻̄^d} |p|`, the supremum over all commuting `d`-tuples of contractions
on finite-dimensional Hilbert spaces and all nonzero polynomials `p`, valued in `[0, ∞]`.
Whether `C(3) < ∞` is an open problem. -/
noncomputable def vonNeumannConstant (d : ℕ) : ℝ≥0∞ :=
  ⨆ r : vonNeumannRatios d, ENNReal.ofReal r

theorem le_vonNeumannConstant {d : ℕ} {r : ℝ} (hr : r ∈ vonNeumannRatios d) :
    ENNReal.ofReal r ≤ vonNeumannConstant d :=
  le_iSup (fun r : vonNeumannRatios d => ENNReal.ofReal r) ⟨r, hr⟩

theorem nonneg_of_mem_vonNeumannRatios {d : ℕ} {r : ℝ} (hr : r ∈ vonNeumannRatios d) :
    0 ≤ r := by
  obtain ⟨ι, _, _, T, p, x, -, -, -, -, rfl⟩ := hr
  exact vecNorm_nonneg _

/-- The trivial value `1` (the constant polynomial on `ℂ¹`). -/
theorem one_mem_vonNeumannRatios (d : ℕ) : (1 : ℝ) ∈ vonNeumannRatios d := by
  have hc : PairwiseCommute (fun _ : Fin d => (0 : Matrix Unit Unit ℂ)) :=
    fun _ _ => Commute.zero_left _
  refine ⟨Unit, inferInstance, inferInstance, fun _ => 0, C 1, fun _ => 1, hc,
    fun _ => ?_, fun z _ => by simp, by simp [vecNorm], ?_⟩
  · unfold IsContraction; simpa using PosSemidef.one
  · rw [polyEval_C hc]; simp [vecNorm]

theorem one_le_vonNeumannConstant (d : ℕ) : 1 ≤ vonNeumannConstant d := by
  simpa using le_vonNeumannConstant (one_mem_vonNeumannRatios d)

/-- Values of the von Neumann ratio multiply under Kronecker products of the operator tuples
and products of polynomials in disjoint sets of variables. -/
theorem mul_mem_vonNeumannRatios {d₁ d₂ : ℕ} {r s : ℝ} (hr : r ∈ vonNeumannRatios d₁)
    (hs : s ∈ vonNeumannRatios d₂) : r * s ∈ vonNeumannRatios (d₁ + d₂) := by
  obtain ⟨ι, _, _, T, p, x, hT, hTc, hp, hx, rfl⟩ := hr
  obtain ⟨κ, _, _, U, q, y, hU, hUc, hq, hy, rfl⟩ := hs
  set S : Fin (d₁ + d₂) → Matrix (ι × κ) (ι × κ) ℂ :=
    Fin.append (fun i => T i ⊗ₖ (1 : Matrix κ κ ℂ)) (fun k => (1 : Matrix ι ι ℂ) ⊗ₖ U k)
    with hSdef
  have hSl : S ∘ Fin.castAdd d₂ = fun i => T i ⊗ₖ (1 : Matrix κ κ ℂ) := by
    funext i; simp [hSdef]
  have hSr : S ∘ Fin.natAdd d₁ = fun k => (1 : Matrix ι ι ℂ) ⊗ₖ U k := by
    funext k; simp [hSdef]
  have hS : PairwiseCommute S := by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [hSdef, Fin.append_left, Fin.append_right] <;>
      unfold Commute SemiconjBy <;>
      simp only [← mul_kronecker_mul, mul_one, one_mul]
    · rw [(hT i j).eq]
    · rw [(hU i j).eq]
  have hl : PairwiseCommute (fun i => T i ⊗ₖ (1 : Matrix κ κ ℂ)) := hSl ▸ hS.comp _
  have hr' : PairwiseCommute (fun k => (1 : Matrix ι ι ℂ) ⊗ₖ U k) := hSr ▸ hS.comp _
  have hevl : polyEval (fun i => T i ⊗ₖ (1 : Matrix κ κ ℂ)) p
      = polyEval T p ⊗ₖ (1 : Matrix κ κ ℂ) :=
    polyEval_comp (fun A => A ⊗ₖ (1 : Matrix κ κ ℂ)) hT hl
      (fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one])
      (fun A B => add_kronecker A B 1)
      (fun A B => by simp only [← mul_kronecker_mul, mul_one]) p
  have hevr : polyEval (fun k => (1 : Matrix ι ι ℂ) ⊗ₖ U k) q
      = (1 : Matrix ι ι ℂ) ⊗ₖ polyEval U q :=
    polyEval_comp (fun B => (1 : Matrix ι ι ℂ) ⊗ₖ B) hU hr'
      (fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one])
      (fun A B => kronecker_add 1 A B)
      (fun A B => by simp only [← mul_kronecker_mul, mul_one]) q
  refine ⟨ι × κ, inferInstance, inferInstance, S,
    rename (Fin.castAdd d₂) p * rename (Fin.natAdd d₁) q,
    fun ab => x ab.1 * y ab.2, hS, fun i => ?_, fun z hz => ?_, ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun k => ?_) i
    · simp only [hSdef, Fin.append_left]; exact (hTc i).kronecker_one
    · simp only [hSdef, Fin.append_right]; exact (hUc k).one_kronecker
  · rw [eval_mul, eval_rename, eval_rename, norm_mul]
    have h1 := hp (z ∘ Fin.castAdd d₂) (fun i => hz _)
    have h2 := hq (z ∘ Fin.natAdd d₁) (fun i => hz _)
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · rw [vecNorm_tmul]
    calc _ ≤ 1 * 1 := mul_le_mul hx hy (vecNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · rw [polyEval_mul hS, polyEval_rename hS, polyEval_rename hS, hSl, hSr, hevl, hevr,
      ← mul_kronecker_mul, mul_one, one_mul, kronecker_mulVec_tmul, vecNorm_tmul]

/-- **Supermultiplicativity.** `C(d₁) C(d₂) ≤ C(d₁ + d₂)`. -/
theorem vonNeumannConstant_mul_le (d₁ d₂ : ℕ) :
    vonNeumannConstant d₁ * vonNeumannConstant d₂ ≤ vonNeumannConstant (d₁ + d₂) := by
  unfold vonNeumannConstant
  rw [ENNReal.iSup_mul]
  refine iSup_le fun r => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun s => ?_
  rw [← ENNReal.ofReal_mul (nonneg_of_mem_vonNeumannRatios r.2)]
  exact le_vonNeumannConstant (mul_mem_vonNeumannRatios r.2 s.2)

/-- `C` is monotone in the number of variables. -/
theorem vonNeumannConstant_mono : Monotone vonNeumannConstant := by
  refine monotone_nat_of_le_succ fun d => ?_
  calc vonNeumannConstant d = vonNeumannConstant d * 1 := (mul_one _).symm
    _ ≤ vonNeumannConstant d * vonNeumannConstant 1 :=
        mul_le_mul_right (one_le_vonNeumannConstant 1) _
    _ ≤ vonNeumannConstant (d + 1) := vonNeumannConstant_mul_le d 1

/-- Holbrook's example realizes the value `6/5` for `d = 3`. -/
theorem six_fifths_mem_vonNeumannRatios : (6 / 5 : ℝ) ∈ vonNeumannRatios 3 := by
  obtain ⟨hc, hcon, -, h6, he, hsup⟩ := holbrook_six_fifths
  refine ⟨Fin 4, inferInstance, inferInstance, holbrook, C (1 / 5) * vkMvPoly, holbrookE, hc,
    hcon, fun z hz => ?_, he.le, ?_⟩
  · rw [eval_mul, eval_C, norm_mul]
    have := hsup z hz
    norm_num
    linarith
  · rw [polyEval_C_mul hc, smul_mulVec, polyEval_holbrook_vk_mulVec, smul_smul,
      vecNorm_smul_holbrookH]
    simp [holbrookE]
    norm_num

theorem six_fifths_le_vonNeumannConstant_three :
    ENNReal.ofReal (6 / 5) ≤ vonNeumannConstant 3 :=
  le_vonNeumannConstant six_fifths_mem_vonNeumannRatios

/-- **Tensor tower.** `(6/5)^m` is attained by `3m` commuting contractions on `ℂ^{4^m}`
(Kronecker products of Holbrook's matrices and the product of `m` copies of `p_VK` in
disjoint variables). -/
theorem six_fifths_pow_mem_vonNeumannRatios (m : ℕ) :
    ((6 / 5 : ℝ) ^ m) ∈ vonNeumannRatios (3 * m) := by
  induction m with
  | zero => simpa using one_mem_vonNeumannRatios 0
  | succ m ih =>
    have h := mul_mem_vonNeumannRatios ih six_fifths_mem_vonNeumannRatios
    rw [← pow_succ, show 3 * m + 3 = 3 * (m + 1) by ring] at h
    exact h

theorem six_fifths_pow_le_vonNeumannConstant (m : ℕ) :
    ENNReal.ofReal ((6 / 5 : ℝ) ^ m) ≤ vonNeumannConstant (3 * m) :=
  le_vonNeumannConstant (six_fifths_pow_mem_vonNeumannRatios m)

/-- `C(d) → ∞` as `d → ∞` (Varopoulos's phenomenon), with the explicit rate
`C(d) ≥ (6/5)^⌊d/3⌋`. -/
theorem tendsto_vonNeumannConstant : Tendsto vonNeumannConstant atTop (𝓝 ∞) := by
  rw [ENNReal.tendsto_nhds_top_iff_nat]
  intro n
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (n : ℝ) (by norm_num : (1 : ℝ) < 6 / 5)
  filter_upwards [eventually_ge_atTop (3 * m)] with d hd
  calc (n : ℝ≥0∞) = ENNReal.ofReal n := (ENNReal.ofReal_natCast n).symm
    _ < ENNReal.ofReal ((6 / 5 : ℝ) ^ m) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hm
    _ ≤ vonNeumannConstant (3 * m) := six_fifths_pow_le_vonNeumannConstant m
    _ ≤ vonNeumannConstant d := vonNeumannConstant_mono hd

/-- Finite-dimensional form of the cone condition `M_{z_i}^* L M_{z_i} ≤ L` for the Gram operator
`L = L_{T,ξ}` of a commuting tuple of contractions: `‖(z_i p)(T) ξ‖ ≤ ‖p(T) ξ‖`. -/
theorem vecNorm_polyEval_X_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {T : Fin d → Matrix ι ι ℂ} (hT : PairwiseCommute T) (hc : ∀ i, IsContraction (T i))
    (i : Fin d) (p : MvPolynomial (Fin d) ℂ) (ξ : ι → ℂ) :
    vecNorm (polyEval T (X i * p) *ᵥ ξ) ≤ vecNorm (polyEval T p *ᵥ ξ) := by
  rw [polyEval_mul hT, polyEval_X hT, ← mulVec_mulVec]
  exact (hc i).vecNorm_le _

end VonNeumannConstant

end PolydiskSchurAglerAndHolbrook
end OperatorTheoryNotes
