import Mathlib
import OperatorTheoryNotes.PolydiskSchurAglerAndHolbrook

/-!
# A one-parameter deformation of the Varopoulos–Kaijser quadratic on Holbrook's matrices

For real `a` let
`p_a(z₁, z₂, z₃) = z₁² + z₂² + z₃² - a (z₁z₂ + z₂z₃ + z₁z₃)`,
so that `p_2 = p_VK`.  On Holbrook's three commuting `4 × 4` contractions
(`⟪f_i, f_j⟫ = -1/2` for `i ≠ j`) one has exactly
`p_a(T₁, T₂, T₃) = (3 + 3a/2) h ⊗ e*` (`polyEval_holbrook_deformed`), so
`‖p_a(T)‖ = 3 + 3a/2` for `a ≥ -2` (`holbrook_deformed_norm`).

The supremum of `|p_a|` over the closed tridisc is reduced, after dehomogenization
`u = z₁/z₃`, `v = z₂/z₃` and the maximum modulus principle, to the real quadratic form
`torusForm a t P σ` in `t = |u + v|²`, `P = Re(uv)`, `σ = Re(u + v)` subject to
`σ² ≤ t ≤ 4`, `P ≥ -1`, `2σ² = t(1 + P)` (`normSq_dehomogenized_eq`, `torus_constraints`).
Explicit sum-of-squares certificates then give:

* `a = 64/25`: `sup_{𝔻̄³} |p_a| = 139/25`, attained at `(1, 1, -1)`
  (`isGreatest_norm_deformedPoly_rational`), hence the von Neumann ratio `171/139`
  (`rational_ratio_mem_vonNeumannRatios`).
* `a = √13 - 1`: `sup_{𝔻̄³} |p_a| = √(14√13 - 19)`, attained at `(w, w, 1)` with
  `Re w = (√13 - 7)/4`, `|w| = 1` (`isGreatest_norm_deformedPoly_sqrt13`), hence the ratio
  `(1/3) √((35 + 13√13)/6) ≈ 1.23132` (`sqrt13_ratio_mem_vonNeumannRatios`).

Since `p_a` is homogeneous of degree `2`, these are lower bounds both for the degree-`2`
homogeneous constant `C(3, 2)` and for the full constant `C(3) = vonNeumannConstant 3`; only the
latter is defined in Lean and stated here (`vonNeumannConstant_three_ge_sqrt13_ratio`), together
with the tensor tower `C(3m) ≥ ((1/3) √((35 + 13√13)/6))^m`.

The value `(1/3) √((35 + 13√13)/6)` is not new: it is the lower bound for `C(3, 2)` of
Grinshpan, Kaliuzhnyi-Verbovetskyi and Woerdeman (Complex Anal. Oper. Theory 7 (2013),
Proposition 6.1), quoted as the best known lower bound by Hartz (Math. Ann. 2024,
arXiv:2311.14548).  The contribution here is a machine-checked proof.  Within the family `p_a`
on Holbrook's matrices the choice `a = √13 - 1` is the critical point of
`a ↦ (3 + 3a/2)² / (4a² + (1-a)² + a²(3-a)²/(a-2))` (numerical scan; not formalized).
Whether `C(3) < ∞` remains OPEN.
-/

namespace OperatorTheoryNotes
namespace HolbrookDeformedQuadratic

open PolydiskSchurAglerAndHolbrook Matrix MvPolynomial
open scoped ENNReal

section Polydisk

/-- The deformed quadratic `z₁² + z₂² + z₃² - a (z₁z₂ + z₂z₃ + z₁z₃)`. -/
def deformedPoly (a : ℝ) (z₁ z₂ z₃ : ℂ) : ℂ :=
  z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 - (a : ℂ) * (z₁ * z₂ + z₂ * z₃ + z₁ * z₃)

/-- The real form equal to `|u² + v² + 1 - a(uv + u + v)|²` on the two-torus, written in
`t = |u + v|²`, `P = Re(uv)`, `σ = Re(u + v)`. -/
def torusForm (a t P σ : ℝ) : ℝ :=
  2 * (t - 2 - a) * (1 + P) - 2 * a * (t - 1 - a) * σ + a ^ 2 * t + (t - 3 - a) ^ 2

theorem normSq_dehomogenized_eq (a : ℝ) (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u ^ 2 + v ^ 2 + 1 - (a : ℂ) * (u * v + u + v)‖ ^ 2
      = torusForm a ((u.re + v.re) ^ 2 + (u.im + v.im) ^ 2) (u.re * v.re - u.im * v.im)
          (u.re + v.re) := by
  have hu' : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u; rw [hu, Complex.normSq_apply] at this; nlinarith
  have hv' : v.re ^ 2 + v.im ^ 2 = 1 := by
    have := Complex.sq_norm v; rw [hv, Complex.normSq_apply] at this; nlinarith
  set w := u ^ 2 + v ^ 2 + 1 - (a : ℂ) * (u * v + u + v) with hw
  have hre : w.re = u.re ^ 2 - u.im ^ 2 + (v.re ^ 2 - v.im ^ 2) + 1
      - a * (u.re * v.re - u.im * v.im + u.re + v.re) := by
    simp [hw, pow_two]
  have him : w.im = 2 * u.re * u.im + 2 * v.re * v.im
      - a * (u.re * v.im + u.im * v.re + u.im + v.im) := by
    simp [hw, pow_two]; ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him, torusForm]
  set x₁ := u.re; set y₁ := u.im; set x₂ := v.re; set y₂ := v.im
  linear_combination
    (a ^ 2 * x₂ ^ 2 + 2 * a ^ 2 * x₂ + a ^ 2 * y₂ ^ 2 - 2 * a * x₁ * x₂ + 4 * a * x₂
      - 2 * a * y₁ * y₂ + 2 * a - 6 * x₁ * x₂ - 8 * x₂ ^ 2 - 2 * y₁ * y₂ - 4 * y₂ ^ 2 + 6) * hu'
    + (2 * a ^ 2 * x₁ + a ^ 2 - 2 * a * x₁ * x₂ + 4 * a * x₁ - 2 * a * y₁ * y₂ + 2 * a
      - 6 * x₁ * x₂ + 4 * y₁ ^ 2 - 2 * y₁ * y₂ - 2) * hv'

/-- The constraints satisfied by `(t, P, σ)` on the two-torus. -/
theorem torus_constraints (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    0 ≤ (u.re + v.re) ^ 2 + (u.im + v.im) ^ 2 ∧
    (u.re + v.re) ^ 2 ≤ (u.re + v.re) ^ 2 + (u.im + v.im) ^ 2 ∧
    (u.re + v.re) ^ 2 + (u.im + v.im) ^ 2 ≤ 4 ∧
    -1 ≤ u.re * v.re - u.im * v.im ∧
    2 * (u.re + v.re) ^ 2
      = ((u.re + v.re) ^ 2 + (u.im + v.im) ^ 2) * (1 + (u.re * v.re - u.im * v.im)) := by
  have h₁ : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u; rw [hu, Complex.normSq_apply] at this; nlinarith
  have h₂ : v.re ^ 2 + v.im ^ 2 = 1 := by
    have := Complex.sq_norm v; rw [hv, Complex.normSq_apply] at this; nlinarith
  set a := u.re; set b := u.im; set c := v.re; set d := v.im
  refine ⟨by positivity, by nlinarith [sq_nonneg (b + d)],
    by nlinarith [sq_nonneg (a - c), sq_nonneg (b - d)],
    by nlinarith [sq_nonneg (a + c), sq_nonneg (b - d)], ?_⟩
  linear_combination (-a * c + b * d - 2 * c ^ 2 + 1) * h₁ + (-a * c + 2 * b ^ 2 + b * d - 1) * h₂

/-- Reduction of the tridisc supremum of `|p_a|` to the real form `torusForm`: a bound
`torusForm ≤ M²` on the constraint set gives `|p_a| ≤ M` on the closed tridisc. -/
theorem norm_deformedPoly_le {a M : ℝ} (hM : 0 ≤ M)
    (hG : ∀ t P σ : ℝ, 0 ≤ t → σ ^ 2 ≤ t → t ≤ 4 → -1 ≤ P → 2 * σ ^ 2 = t * (1 + P) →
      torusForm a t P σ ≤ M ^ 2)
    (z₁ z₂ z₃ : ℂ) (h₁ : ‖z₁‖ ≤ 1) (h₂ : ‖z₂‖ ≤ 1) (h₃ : ‖z₃‖ ≤ 1) :
    ‖deformedPoly a z₁ z₂ z₃‖ ≤ M := by
  have hdeh : ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 →
      ‖u ^ 2 + v ^ 2 + 1 - (a : ℂ) * (u * v + u + v)‖ ≤ M := by
    intro u v hu hv
    obtain ⟨c0, c1, c2, c3, c4⟩ := torus_constraints u v hu hv
    have hsq := normSq_dehomogenized_eq a u v hu hv
    have := hG _ _ _ c0 c1 c2 c3 c4
    rw [← hsq] at this
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hM two_ne_zero).mp this
  have htorus : ∀ w₁ w₂ w₃ : ℂ, ‖w₁‖ = 1 → ‖w₂‖ = 1 → ‖w₃‖ = 1 →
      ‖deformedPoly a w₁ w₂ w₃‖ ≤ M := by
    intro w₁ w₂ w₃ e₁ e₂ e₃
    have hw₃ : w₃ ≠ 0 := by rintro rfl; simp at e₃
    have hfac : deformedPoly a w₁ w₂ w₃ = w₃ ^ 2 * ((w₁ / w₃) ^ 2 + (w₂ / w₃) ^ 2 + 1
        - (a : ℂ) * ((w₁ / w₃) * (w₂ / w₃) + w₁ / w₃ + w₂ / w₃)) := by
      unfold deformedPoly; field_simp; ring
    rw [hfac, norm_mul, norm_pow, e₃, one_pow, one_mul]
    exact hdeh _ _ (by rw [norm_div, e₁, e₃, div_one]) (by rw [norm_div, e₂, e₃, div_one])
  have hd : ∀ (b c : ℂ), Differentiable ℂ (fun ζ => deformedPoly a ζ b c) ∧
      Differentiable ℂ (fun ζ => deformedPoly a b ζ c) ∧
      Differentiable ℂ (fun ζ => deformedPoly a b c ζ) := by
    intro b c; unfold deformedPoly; refine ⟨?_, ?_, ?_⟩ <;> fun_prop
  have s₁ : ∀ b c d : ℂ, ‖b‖ = 1 → ‖c‖ = 1 → ‖d‖ ≤ 1 → ‖deformedPoly a b c d‖ ≤ M :=
    fun b c d hb hc hd' => norm_le_of_norm_le_on_circle (hd b c).2.2
      (fun ζ hζ => htorus b c ζ hb hc hζ) hd'
  have s₂ : ∀ b c d : ℂ, ‖b‖ = 1 → ‖c‖ ≤ 1 → ‖d‖ ≤ 1 → ‖deformedPoly a b c d‖ ≤ M :=
    fun b c d hb hc hd' => norm_le_of_norm_le_on_circle (hd b d).2.1
      (fun ζ hζ => s₁ b ζ d hb hζ hd') hc
  exact norm_le_of_norm_le_on_circle (hd z₂ z₃).1 (fun ζ hζ => s₂ ζ z₂ z₃ hζ h₂ h₃) h₁

/-- Sum-of-squares certificate for `a = 64/25`: `torusForm ≤ (139/25)²` on the constraint set.
The extremal point `t = 4`, `σ = -2` lies on the boundary `σ² = t`. -/
theorem torusForm_le_rational (t P σ : ℝ) (ht0 : 0 ≤ t) (hσ : σ ^ 2 ≤ t) (ht4 : t ≤ 4)
    (hP : -1 ≤ P) (key : 2 * σ ^ 2 = t * (1 + P)) :
    torusForm (64 / 25) t P σ ≤ (139 / 25) ^ 2 := by
  rcases ht0.lt_or_eq with htpos | ht0'
  · -- `F = t (M - G)` with `P` eliminated
    set F := t * (139 / 25) ^ 2 - 4 * (t - 2 - 64 / 25) * σ ^ 2
      + 2 * (64 / 25) * (t - 1 - 64 / 25) * σ * t - (64 / 25) ^ 2 * t ^ 2
      - t * (t - 3 - 64 / 25) ^ 2 with hFdef
    have hF : t * ((139 / 25) ^ 2 - torusForm (64 / 25) t P σ) = F := by
      rw [hFdef, torusForm]; linear_combination 2 * (t - 2 - 64 / 25) * key
    set A : ℝ := 456 / 25 - 2498 * t / 625 with hA
    have hApos : 0 < A := by rw [hA]; linarith
    set Q := F - 2 * t / 625 * (t - σ ^ 2) with hQ
    have hQid : 4 * A * Q = (2 * A * σ + 2 * (64 / 25) * (t - 1 - 64 / 25) * t) ^ 2
        + 4 * t * (2 * t * (4 - t) * (499375 * t + 8548) / 390625) := by
      rw [hQ, hFdef, hA]; ring
    have hQ0 : 0 ≤ Q := by
      have : 0 ≤ 4 * A * Q := by
        rw [hQid]
        have : 0 ≤ 4 * t * (2 * t * (4 - t) * (499375 * t + 8548) / 390625) := by
          have h4 : 0 ≤ 4 - t := by linarith
          positivity
        positivity
      exact (mul_nonneg_iff_of_pos_left (by positivity)).mp this
    have hF0 : 0 ≤ F := by
      have : 0 ≤ 2 * t / 625 * (t - σ ^ 2) := mul_nonneg (by positivity) (by linarith)
      linarith
    rw [← hF] at hF0
    have := (mul_nonneg_iff_of_pos_left htpos).mp hF0
    linarith
  · subst ht0'
    have hσ0 : σ = 0 := by nlinarith [sq_nonneg σ]
    subst hσ0
    unfold torusForm
    nlinarith

/-- Sum-of-squares certificate for `a = s - 1`, `s = √13`: `torusForm ≤ 14s - 19` on the
constraint set.  The certificate is `4A · t(M - G) = (2Aσ + B)² + 4t (4 - t)(10 - 2s)(t - t₀)²`
with `A = 4(1 + s - t)`, `B = 2a(t - 1 - a)t`, `t₀ = (s - 3)/2`; the extremal point is
`t = 4`, `σ = (s - 7)/2`, in the interior of `σ² ≤ t`. -/
theorem torusForm_le_sqrt13 {s : ℝ} (hs : s ^ 2 = 13) (hs0 : 0 ≤ s) (t P σ : ℝ) (ht0 : 0 ≤ t)
    (hσ : σ ^ 2 ≤ t) (ht4 : t ≤ 4) (hP : -1 ≤ P) (key : 2 * σ ^ 2 = t * (1 + P)) :
    torusForm (s - 1) t P σ ≤ 14 * s - 19 := by
  have hs36 : 18 / 5 ≤ s := by nlinarith
  have hs4 : s ≤ 4 := by nlinarith
  rcases ht0.lt_or_eq with htpos | ht0'
  · set a := s - 1 with ha
    set F := t * (14 * s - 19) - 4 * (t - 2 - a) * σ ^ 2 + 2 * a * (t - 1 - a) * σ * t
      - a ^ 2 * t ^ 2 - t * (t - 3 - a) ^ 2 with hFdef
    have hF : t * ((14 * s - 19) - torusForm a t P σ) = F := by
      rw [hFdef, torusForm]; linear_combination 2 * (t - 2 - a) * key
    set A : ℝ := 4 * (2 + a - t) with hA
    have hApos : 0 < A := by rw [hA, ha]; linarith
    have hid : 4 * A * F = (2 * A * σ + 2 * a * (t - 1 - a) * t) ^ 2
        + 4 * t * ((4 - t) * (10 - 2 * s) * (t - (s - 3) / 2) ^ 2) := by
      rw [hFdef, hA, ha]
      linear_combination
        (-2 * t * (2 * s ^ 2 * t - 4 * s * t ^ 2 + 5 * s * t + 4 * s + 2 * t ^ 3 - 4 * t ^ 2
          + t - 28)) * hs
    have hF0 : 0 ≤ F := by
      have : 0 ≤ 4 * A * F := by
        rw [hid]
        have h4 : 0 ≤ 4 - t := by linarith
        have h10 : 0 ≤ 10 - 2 * s := by linarith
        positivity
      exact (mul_nonneg_iff_of_pos_left (by positivity)).mp this
    rw [← hF] at hF0
    have := (mul_nonneg_iff_of_pos_left htpos).mp hF0
    linarith
  · subst ht0'
    have hσ0 : σ = 0 := by nlinarith [sq_nonneg σ]
    subst hσ0
    unfold torusForm
    nlinarith

/-- `|p_{64/25}| ≤ 139/25` on the closed tridisc. -/
theorem norm_deformedPoly_rational_le (z₁ z₂ z₃ : ℂ) (h₁ : ‖z₁‖ ≤ 1) (h₂ : ‖z₂‖ ≤ 1)
    (h₃ : ‖z₃‖ ≤ 1) : ‖deformedPoly (64 / 25) z₁ z₂ z₃‖ ≤ 139 / 25 :=
  norm_deformedPoly_le (by norm_num) torusForm_le_rational z₁ z₂ z₃ h₁ h₂ h₃

theorem deformedPoly_rational_one_one_neg_one :
    deformedPoly (64 / 25) 1 1 (-1) = 139 / 25 := by
  unfold deformedPoly; push_cast; ring

/-- `sup_{𝔻̄³} |p_{64/25}| = 139/25 = 3 + a`, attained at `(1, 1, -1)`. -/
theorem isGreatest_norm_deformedPoly_rational :
    IsGreatest {r : ℝ | ∃ z₁ z₂ z₃ : ℂ, ‖z₁‖ ≤ 1 ∧ ‖z₂‖ ≤ 1 ∧ ‖z₃‖ ≤ 1 ∧
      r = ‖deformedPoly (64 / 25) z₁ z₂ z₃‖} (139 / 25) := by
  refine ⟨⟨1, 1, -1, by simp, by simp, by simp, ?_⟩, ?_⟩
  · rw [deformedPoly_rational_one_one_neg_one]
    rw [show ((139 / 25 : ℂ)) = ((139 / 25 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by norm_num)]
  · rintro r ⟨z₁, z₂, z₃, h₁, h₂, h₃, rfl⟩
    exact norm_deformedPoly_rational_le z₁ z₂ z₃ h₁ h₂ h₃

/-- `|p_{√13 - 1}| ≤ √(14√13 - 19)` on the closed tridisc. -/
theorem norm_deformedPoly_sqrt13_le (z₁ z₂ z₃ : ℂ) (h₁ : ‖z₁‖ ≤ 1) (h₂ : ‖z₂‖ ≤ 1)
    (h₃ : ‖z₃‖ ≤ 1) :
    ‖deformedPoly (Real.sqrt 13 - 1) z₁ z₂ z₃‖ ≤ Real.sqrt (14 * Real.sqrt 13 - 19) := by
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg _
  have hM : 0 ≤ 14 * Real.sqrt 13 - 19 := by nlinarith
  refine norm_deformedPoly_le (Real.sqrt_nonneg _) (fun t P σ c0 c1 c2 c3 c4 => ?_) z₁ z₂ z₃
    h₁ h₂ h₃
  rw [Real.sq_sqrt hM]
  exact torusForm_le_sqrt13 hs hs0 t P σ c0 c1 c2 c3 c4

/-- The extremal point `(w, w, 1)` for `a = √13 - 1`: `Re w = (√13 - 7)/4`, `|w| = 1`. -/
noncomputable def sqrt13Extremal : ℂ :=
  ⟨(Real.sqrt 13 - 7) / 4, Real.sqrt (1 - ((Real.sqrt 13 - 7) / 4) ^ 2)⟩

theorem sqrt13Extremal_aux :
    sqrt13Extremal.im ^ 2 + sqrt13Extremal.re ^ 2 = 1 := by
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg _
  have h : 0 ≤ 1 - ((Real.sqrt 13 - 7) / 4) ^ 2 := by nlinarith
  simp only [sqrt13Extremal]
  rw [Real.sq_sqrt h]; ring

theorem norm_sqrt13Extremal : ‖sqrt13Extremal‖ = 1 := by
  have h := sqrt13Extremal_aux
  have hsq : ‖sqrt13Extremal‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
  nlinarith [norm_nonneg sqrt13Extremal]

theorem norm_deformedPoly_sqrt13Extremal :
    ‖deformedPoly (Real.sqrt 13 - 1) sqrt13Extremal sqrt13Extremal 1‖
      = Real.sqrt (14 * Real.sqrt 13 - 19) := by
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg _
  have hw := norm_sqrt13Extremal
  have heq : deformedPoly (Real.sqrt 13 - 1) sqrt13Extremal sqrt13Extremal 1
      = sqrt13Extremal ^ 2 + sqrt13Extremal ^ 2 + 1
        - ((Real.sqrt 13 - 1 : ℝ) : ℂ) * (sqrt13Extremal * sqrt13Extremal + sqrt13Extremal
          + sqrt13Extremal) := by
    unfold deformedPoly; ring
  have hsq := normSq_dehomogenized_eq (Real.sqrt 13 - 1) _ _ hw hw
  rw [← heq] at hsq
  have hy := sqrt13Extremal_aux
  have hre : sqrt13Extremal.re = (Real.sqrt 13 - 7) / 4 := rfl
  rw [hre] at hy hsq
  set y := sqrt13Extremal.im
  set s := Real.sqrt 13
  have hval : torusForm (s - 1) (((s - 7) / 4 + (s - 7) / 4) ^ 2 + (y + y) ^ 2)
      ((s - 7) / 4 * ((s - 7) / 4) - y * y) ((s - 7) / 4 + (s - 7) / 4) = 14 * s - 19 := by
    unfold torusForm
    linear_combination (3 * s ^ 2 / 2 - 3 * s + 8 * y ^ 2 + 103 / 2) * hy
      + (3 * s / 4 - 11 / 4) * hs
  rw [hval] at hsq
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- `sup_{𝔻̄³} |p_{√13-1}| = √(14√13 - 19) ≈ 5.6105`, attained at `(w, w, 1)`. -/
theorem isGreatest_norm_deformedPoly_sqrt13 :
    IsGreatest {r : ℝ | ∃ z₁ z₂ z₃ : ℂ, ‖z₁‖ ≤ 1 ∧ ‖z₂‖ ≤ 1 ∧ ‖z₃‖ ≤ 1 ∧
      r = ‖deformedPoly (Real.sqrt 13 - 1) z₁ z₂ z₃‖} (Real.sqrt (14 * Real.sqrt 13 - 19)) := by
  refine ⟨⟨sqrt13Extremal, sqrt13Extremal, 1, norm_sqrt13Extremal.le,
    norm_sqrt13Extremal.le, by simp, norm_deformedPoly_sqrt13Extremal.symm⟩, ?_⟩
  rintro r ⟨z₁, z₂, z₃, h₁, h₂, h₃, rfl⟩
  exact norm_deformedPoly_sqrt13_le z₁ z₂ z₃ h₁ h₂ h₃

end Polydisk

section Holbrook

/-- `p_a` as an element of `ℂ[z₀, z₁, z₂]`. -/
noncomputable def deformedMvPoly (a : ℝ) : MvPolynomial (Fin 3) ℂ :=
  X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - C (a : ℂ) * (X 0 * X 1 + X 1 * X 2 + X 0 * X 2)

theorem eval_deformedMvPoly (a : ℝ) (z : Fin 3 → ℂ) :
    eval z (deformedMvPoly a) = deformedPoly a (z 0) (z 1) (z 2) := by
  simp [deformedMvPoly, deformedPoly]

/-- `p_a` is homogeneous of degree `2`. -/
theorem deformedMvPoly_isHomogeneous (a : ℝ) : (deformedMvPoly a).IsHomogeneous 2 := by
  have hX : ∀ i : Fin 3, (X i : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
    fun i => isHomogeneous_X ℂ i
  have hXX : ∀ i j : Fin 3, (X i * X j : MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 :=
    fun i j => (hX i).mul (hX j)
  have hsq : ∀ i : Fin 3, (X i ^ 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 :=
    fun i => by rw [pow_two]; exact hXX i i
  have hC : (C (a : ℂ) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 0 := isHomogeneous_C _ _
  unfold deformedMvPoly
  refine (((hsq 0).add (hsq 1)).add (hsq 2)).sub ?_
  simpa using hC.mul (((hXX 0 1).add (hXX 1 2)).add (hXX 0 2))

/-- `p_a(T₁, T₂, T₃) = (3 + 3a/2) h ⊗ e*` on Holbrook's matrices. -/
theorem polyEval_holbrook_deformed (a : ℝ) :
    polyEval holbrook (deformedMvPoly a)
      = (3 + 3 * (a : ℂ) / 2) • vecMulVec holbrookH (star holbrookE) := by
  rw [polyEval_eq holbrook_pairwiseCommute]
  simp only [deformedMvPoly, map_sub, map_add, map_mul, polyEvalHom_X, pow_two]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]
  simp only [holbrook_mul, holbrookF_gram]
  simp only [ite_true, Fin.reduceEq, ite_false]
  module

theorem polyEval_holbrook_deformed_mulVec (a : ℝ) (x : Fin 4 → ℂ) :
    polyEval holbrook (deformedMvPoly a) *ᵥ x = ((3 + 3 * (a : ℂ) / 2) * x 0) • holbrookH := by
  rw [polyEval_holbrook_deformed, star_holbrookE]
  funext k
  fin_cases k <;> simp [mulVec, dotProduct, holbrookE, holbrookH, Fin.sum_univ_four]

/-- `‖p_a(T)‖ = 3 + 3a/2` for `a ≥ -2`: the bound holds on all vectors and is attained at `e`. -/
theorem holbrook_deformed_norm {a : ℝ} (ha : -2 ≤ a) :
    (∀ x : Fin 4 → ℂ, vecNorm (polyEval holbrook (deformedMvPoly a) *ᵥ x)
        ≤ (3 + 3 * a / 2) * vecNorm x) ∧
    vecNorm (polyEval holbrook (deformedMvPoly a) *ᵥ holbrookE) = 3 + 3 * a / 2 := by
  have hc : ‖(3 + 3 * (a : ℂ) / 2)‖ = 3 + 3 * a / 2 := by
    rw [show (3 + 3 * (a : ℂ) / 2) = ((3 + 3 * a / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  refine ⟨fun x => ?_, ?_⟩
  · rw [polyEval_holbrook_deformed_mulVec, vecNorm_smul_holbrookH, norm_mul, hc]
    exact mul_le_mul_of_nonneg_left (norm_coord_le_vecNorm x 0) (by linarith)
  · rw [polyEval_holbrook_deformed_mulVec, vecNorm_smul_holbrookH]
    simp [holbrookE, hc]

end Holbrook

section VonNeumannConstant

/-- If `|p_a| ≤ M` on the closed tridisc, then `(3 + 3a/2)/M` is a von Neumann ratio. -/
theorem deformed_ratio_mem_vonNeumannRatios {a M : ℝ} (ha : -2 ≤ a) (hM : 0 < M)
    (hsup : ∀ z₁ z₂ z₃ : ℂ, ‖z₁‖ ≤ 1 → ‖z₂‖ ≤ 1 → ‖z₃‖ ≤ 1 → ‖deformedPoly a z₁ z₂ z₃‖ ≤ M) :
    (3 + 3 * a / 2) / M ∈ vonNeumannRatios 3 := by
  obtain ⟨-, h⟩ := holbrook_deformed_norm ha
  refine ⟨Fin 4, inferInstance, inferInstance, holbrook, C ((1 / M : ℝ) : ℂ) * deformedMvPoly a,
    holbrookE, holbrook_pairwiseCommute, holbrook_isContraction, fun z hz => ?_,
    vecNorm_holbrookE.le, ?_⟩
  · rw [eval_mul, eval_C, eval_deformedMvPoly, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have := hsup _ _ _ (hz 0) (hz 1) (hz 2)
    rw [one_div, inv_mul_le_iff₀ hM, mul_one]
    exact this
  · rw [polyEval_C_mul holbrook_pairwiseCommute, smul_mulVec, vecNorm_eq_norm,
      WithLp.toLp_smul, norm_smul, ← vecNorm_eq_norm, h, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    ring

/-- The rational ratio `171/139` (from `a = 64/25`). -/
theorem rational_ratio_mem_vonNeumannRatios : (171 / 139 : ℝ) ∈ vonNeumannRatios 3 := by
  have h := deformed_ratio_mem_vonNeumannRatios (a := 64 / 25) (M := 139 / 25) (by norm_num)
    (by norm_num) fun z₁ z₂ z₃ h₁ h₂ h₃ => norm_deformedPoly_rational_le z₁ z₂ z₃ h₁ h₂ h₃
  convert h using 1; norm_num

theorem vonNeumannConstant_three_ge_rational :
    ENNReal.ofReal (171 / 139) ≤ vonNeumannConstant 3 :=
  le_vonNeumannConstant rational_ratio_mem_vonNeumannRatios

/-- The Grinshpan–Kaliuzhnyi-Verbovetskyi–Woerdeman constant `(1/3) √((35 + 13√13)/6)`. -/
noncomputable def sqrt13Ratio : ℝ := 1 / 3 * Real.sqrt ((35 + 13 * Real.sqrt 13) / 6)

theorem sqrt13Ratio_eq :
    sqrt13Ratio = (3 + 3 * (Real.sqrt 13 - 1) / 2) / Real.sqrt (14 * Real.sqrt 13 - 19) := by
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg _
  have hM : 0 < 14 * Real.sqrt 13 - 19 := by nlinarith
  have hMs : 0 < Real.sqrt (14 * Real.sqrt 13 - 19) := Real.sqrt_pos.mpr hM
  rw [eq_div_iff hMs.ne', sqrt13Ratio, mul_assoc, ← Real.sqrt_mul (by positivity)]
  have hsq : (35 + 13 * Real.sqrt 13) / 6 * (14 * Real.sqrt 13 - 19)
      = (3 * (3 + 3 * (Real.sqrt 13 - 1) / 2)) ^ 2 := by
    linear_combination (91 / 3 - 81 / 4) * hs
  rw [hsq, Real.sqrt_sq (by nlinarith)]
  ring

theorem sqrt13Ratio_mem_vonNeumannRatios : sqrt13Ratio ∈ vonNeumannRatios 3 := by
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg _
  have hM : 0 < 14 * Real.sqrt 13 - 19 := by nlinarith
  rw [sqrt13Ratio_eq]
  exact deformed_ratio_mem_vonNeumannRatios (by nlinarith) (Real.sqrt_pos.mpr hM)
    fun z₁ z₂ z₃ h₁ h₂ h₃ => norm_deformedPoly_sqrt13_le z₁ z₂ z₃ h₁ h₂ h₃

/-- `C(3) ≥ (1/3) √((35 + 13√13)/6) ≈ 1.23132` (Grinshpan–Kaliuzhnyi-Verbovetskyi–Woerdeman;
the witness polynomial is homogeneous of degree `2`, so the same bound holds for `C(3, 2)`). -/
theorem vonNeumannConstant_three_ge_sqrt13Ratio :
    ENNReal.ofReal sqrt13Ratio ≤ vonNeumannConstant 3 :=
  le_vonNeumannConstant sqrt13Ratio_mem_vonNeumannRatios

/-- Numerical comparison: `6/5 < 171/139 < sqrt13Ratio < 1.2314`. -/
theorem sqrt13Ratio_bounds :
    (6 / 5 : ℝ) < 171 / 139 ∧ (171 / 139 : ℝ) < sqrt13Ratio ∧ sqrt13Ratio < 12314 / 10000 := by
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg _
  have hs1 : 3605 / 1000 < Real.sqrt 13 := by nlinarith
  have hs2 : Real.sqrt 13 < 3606 / 1000 := by nlinarith
  set x := (35 + 13 * Real.sqrt 13) / 6 with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hr : sqrt13Ratio = 1 / 3 * Real.sqrt x := rfl
  have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
  have hsx0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [hr]; nlinarith
  · rw [hr]; nlinarith

/-- **Tensor tower.** Any von Neumann ratio `r` for `d = 3` gives `r^m` for `d = 3m`. -/
theorem pow_mem_vonNeumannRatios_three {r : ℝ} (hr : r ∈ vonNeumannRatios 3) (m : ℕ) :
    r ^ m ∈ vonNeumannRatios (3 * m) := by
  induction m with
  | zero => simpa using one_mem_vonNeumannRatios 0
  | succ m ih =>
    have h := mul_mem_vonNeumannRatios ih hr
    rw [← pow_succ, show 3 * m + 3 = 3 * (m + 1) by ring] at h
    exact h

/-- `C(3m) ≥ ((1/3) √((35 + 13√13)/6))^m`. -/
theorem sqrt13Ratio_pow_le_vonNeumannConstant (m : ℕ) :
    ENNReal.ofReal (sqrt13Ratio ^ m) ≤ vonNeumannConstant (3 * m) :=
  le_vonNeumannConstant (pow_mem_vonNeumannRatios_three sqrt13Ratio_mem_vonNeumannRatios m)

/-- `C(3m) ≥ (171/139)^m`. -/
theorem rational_ratio_pow_le_vonNeumannConstant (m : ℕ) :
    ENNReal.ofReal ((171 / 139 : ℝ) ^ m) ≤ vonNeumannConstant (3 * m) :=
  le_vonNeumannConstant (pow_mem_vonNeumannRatios_three rational_ratio_mem_vonNeumannRatios m)

end VonNeumannConstant

end HolbrookDeformedQuadratic
end OperatorTheoryNotes
