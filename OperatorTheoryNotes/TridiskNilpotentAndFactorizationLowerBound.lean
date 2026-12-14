import Mathlib
import OperatorTheoryNotes.TridiskInhomogeneousBesovAndFoguel
import OperatorTheoryNotes.AndoDilationTheorem

/-!
# Tridisk von Neumann bounds: a nilpotent coordinate, and optimality of the logarithm in the
factorization method

Reference: M. Hartz, *Von Neumann's inequality on the polydisc*, Math. Ann. 391 (2025), no. 4, 5235–5264 (arXiv:2311.14548;
result numbers as in arXiv v2).

Hartz's Proposition 3.1 (formalized as `norm_polyOp_le_log`) bounds `‖p(T)‖` by
`K_{B+1} ‖p‖_∞`, where `B` is the degree of `p` in `z₃` and `K_q = ∑_{l<q} c_l²`,
`c_l = 4^{-l} C(2l,l)`. The constant `K_q` is the product `‖u‖₂ ‖v‖₂` of the factorization
`u * v = 1` on `[0, B]` with `u = v = (c_l)` used in the Fourier averaging argument
(`norm_opEval_le_of_factorization`). This file records three facts about this mechanism.

* `norm_polyOp_le_of_pow_eq_zero`, `norm_polyOp_le_of_pow_eq_zero_log` and the unconditional
  `norm_polyOp_le_of_nilpotent`: if `T₃ ^ (k + 1) = 0` (hypothesis `hk`, `k ≥ 0`), then for
  **every** polynomial `p` (no restriction on the degree),
  `‖p(T)‖ ≤ 2 K_{3k+3} ‖p‖_∞ ≤ (8/3 + (2/3) log(3k+2)) ‖p‖_∞`.
  Proof: a de la Vallée-Poussin multiplier in `z₃` equal to `1` on `[0, k]` and `0` on
  `[3k+3, ∞)` does not change `p(T)` and at most doubles the sup norm; then Hartz's
  Proposition 3.1 applies with `z₃`-degree `< 3k+3`. Consequently the von Neumann constant of
  commuting contraction triples in which one operator is nilpotent of index `≤ k + 1` is
  `O(log (k + 2))`, uniformly in the degree of `p`; on `ℂ^m` this gives `O(log m)` for such triples.
  This is a direct corollary of Hartz's estimate, recorded in explicit form.
* `cbc_sq_ge`, `sum_sq_cbc_ge_log`: `c_l² ≥ 1/(4l)` for `l ≥ 1`, hence
  `K_{N+1} ≥ 1 + log(N+1)/4`; together with `sum_sq_cbc_le_log`, `K_{N+1}` is between
  `1 + log(N+1)/4` and `4/3 + log(N)/3`.
* `harmonic_le_four_mul_factorization` and `log_le_four_mul_factorization`: **every**
  factorization `u * v = 1` on `[0, n]` (truncated convolution, `u, v` supported on `[0, n]`)
  has `‖u‖₂ ‖v‖₂ ≥ H_{n+1}/4 ≥ log(n+2)/4`. Proof: pair with the truncated Hilbert matrix
  `[j + l ≤ n]/(j + l + 1)` and bound it by `4` with the Schur test (weights `(j+1)^{-1/2}`).
  Hence the logarithm in Hartz's Proposition 3.1 cannot be removed by any other choice of
  factorization within the Fourier-averaging argument: the factorization constant is
  `≍ log n`. (The sharp value is Landau's constant `K_{n+1}`; not formalized.)
* `norm_polyOp_le_of_norm_lt_one`, `norm_polyOp_le_of_strict_contraction`: if `‖T₃‖ ≤ r < 1`,
  then for every `k`, `‖p(T)‖ ≤ (2 K_{3k+3} + r^{k+1}/(1-r)) ‖p‖_∞` for all polynomials;
  the tail `∑_{j>k} T₃^j p_j(T₁,T₂)` is bounded with the Cauchy estimate
  `norm_coeff_le_of_sup` and Andô's inequality. With `k ≈ log(1/(1-r))/(1-r)` the constant is
  `O(log(1/(1-r)))`, uniformly in the degree.

None of this decides whether `sup ‖p(T)‖ / ‖p‖_∞ < ∞` over all commuting contraction triples
and all polynomials (the tridisk von Neumann problem); that question remains open.
-/

open Finset

namespace OperatorTheoryNotes.TridiskNilpotentAndFactorizationLowerBound

open OperatorTheoryNotes.TridiskHomogeneousVonNeumann
open OperatorTheoryNotes.TridiskInhomogeneousBesovAndFoguel

/-! ## Two-sided logarithmic size of Hartz's constant -/

section Constants

theorem cbc_zero : cbc 0 = 1 := by simp [cbc]

theorem cbc_one : cbc 1 = 1 / 2 := by
  rw [cbc_succ, cbc_zero]; norm_num

/-- Wallis-type lower bound `c_l² ≥ 1/(4l)` for `l ≥ 1`. -/
theorem cbc_sq_ge {l : ℕ} (hl : 1 ≤ l) : 1 / (4 * (l : ℚ)) ≤ cbc l ^ 2 := by
  induction l, hl using Nat.le_induction with
  | base => rw [cbc_one]; norm_num
  | succ l hl ih =>
    rw [cbc_succ, div_pow, mul_pow]
    have hl0 : (1 : ℚ) ≤ l := by exact_mod_cast hl
    have h3 : (0 : ℚ) ≤ cbc l ^ 2 := sq_nonneg _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 1 ≤ cbc l ^ 2 * (4 * l) := by
      rwa [div_le_iff₀ (by positivity)] at ih
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℚ) ≤ (2 * l + 1) ^ 2 * (l + 1))]

theorem sum_sq_cbc_ge (N : ℕ) : 1 + harmonic N / 4 ≤ ∑ l ∈ range (N + 1), cbc l ^ 2 := by
  rw [sum_range_succ', harmonic, sum_div, cbc_zero, one_pow, add_comm]
  gcongr with i
  refine le_trans (le_of_eq ?_) (cbc_sq_ge (l := i + 1) (by omega))
  push_cast; field_simp

/-- `K_{N+1} ≥ 1 + log(N+1)/4`: Hartz's constant grows logarithmically (compare
`sum_sq_cbc_le_log`: `K_{N+1} ≤ 4/3 + log(N)/3`). -/
theorem sum_sq_cbc_ge_log (N : ℕ) :
    1 + Real.log (N + 1) / 4 ≤ ((∑ l ∈ range (N + 1), cbc l ^ 2 : ℚ) : ℝ) := by
  have h1 : ((1 + harmonic N / 4 : ℚ) : ℝ) ≤ ((∑ l ∈ range (N + 1), cbc l ^ 2 : ℚ) : ℝ) := by
    exact_mod_cast sum_sq_cbc_ge N
  have h2 := log_add_one_le_harmonic N
  push_cast at h1 h2 ⊢
  linarith

end Constants

/-! ## Schur test for the truncated Hilbert matrix -/

section Schur

theorem inv_sqrt_le_two_mul_sub (m : ℕ) :
    1 / √((m : ℝ) + 1) ≤ 2 * (√((m : ℝ) + 1) - √(m : ℝ)) := by
  have hm : (0 : ℝ) ≤ m := by positivity
  have hs1 : 0 < √((m : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hs0 : 0 ≤ √(m : ℝ) := Real.sqrt_nonneg _
  have e1 := Real.sq_sqrt (show (0 : ℝ) ≤ m + 1 by positivity)
  have e0 := Real.sq_sqrt hm
  rw [div_le_iff₀ hs1]
  -- `2 √m √(m+1) ≤ 2m + 1` since `(√(m+1) - √m)² ≥ 0`
  nlinarith [sq_nonneg (√((m : ℝ) + 1) - √(m : ℝ))]

theorem sum_inv_sqrt_le (m : ℕ) : ∑ l ∈ range m, 1 / √((l : ℝ) + 1) ≤ 2 * √(m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have := inv_sqrt_le_two_mul_sub m
    push_cast
    linarith

theorem inv_pow_three_halves_le (l : ℕ) (hl : 1 ≤ l) :
    1 / (((l : ℝ) + 1) * √((l : ℝ) + 1)) ≤ 2 / √(l : ℝ) - 2 / √((l : ℝ) + 1) := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hs1 : 0 < √((l : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hs0 : 0 < √(l : ℝ) := Real.sqrt_pos.2 (by linarith)
  have e1 := Real.sq_sqrt (show (0 : ℝ) ≤ l + 1 by positivity)
  have e0 := Real.sq_sqrt (show (0 : ℝ) ≤ l by positivity)
  have hlt : √(l : ℝ) ≤ √((l : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  rw [div_sub_div _ _ hs0.ne' hs1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  -- `√l √(l+1) ≤ l + 1/2` and `(√(l+1) - √l)(√(l+1) + √l) = 1`
  have hprod : √(l : ℝ) * √((l : ℝ) + 1) ≤ l + 1 / 2 := by
    nlinarith [sq_nonneg (√((l : ℝ) + 1) - √(l : ℝ))]
  have hdiff : (√((l : ℝ) + 1) - √(l : ℝ)) * (√((l : ℝ) + 1) + √(l : ℝ)) = 1 := by
    nlinarith
  have hsum : √((l : ℝ) + 1) + √(l : ℝ) ≤ 2 * √((l : ℝ) + 1) := by linarith
  -- goal: `√l √(l+1) ≤ (2√(l+1) - 2√l) (l+1) √(l+1)`
  have hd0 : 0 < √((l : ℝ) + 1) - √(l : ℝ) := by
    nlinarith
  have key : √(l : ℝ) * √((l : ℝ) + 1) ≤
      (2 * √((l : ℝ) + 1) - 2 * √(l : ℝ)) * (((l : ℝ) + 1) * √((l : ℝ) + 1)) := by
    -- `(√(l+1) - √l) · 2 √(l+1) ≥ (√(l+1) - √l)(√(l+1) + √l) = 1`
    have h1 : 1 ≤ (√((l : ℝ) + 1) - √(l : ℝ)) * (2 * √((l : ℝ) + 1)) := by
      calc (1 : ℝ) = (√((l : ℝ) + 1) - √(l : ℝ)) * (√((l : ℝ) + 1) + √(l : ℝ)) := hdiff.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum hd0.le
    have h2 : (√((l : ℝ) + 1) - √(l : ℝ)) * (2 * √((l : ℝ) + 1)) * ((l : ℝ) + 1)
        = (2 * √((l : ℝ) + 1) - 2 * √(l : ℝ)) * (((l : ℝ) + 1) * √((l : ℝ) + 1)) := by ring
    nlinarith
  linarith [key]

theorem sum_Ico_inv_pow_three_halves_le (j : ℕ) {m : ℕ} (hm : j + 1 ≤ m) :
    ∑ l ∈ Ico (j + 1) m, 1 / (((l : ℝ) + 1) * √((l : ℝ) + 1))
      ≤ 2 / √((j : ℝ) + 1) - 2 / √(m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ico_succ_top hm]
    have := inv_pow_three_halves_le m (by omega)
    push_cast
    linarith

/-- Schur row bound: `∑_{l} √(j+1) / (√(l+1) (j+l+1)) ≤ 4`. -/
theorem schur_row_le (j L : ℕ) :
    ∑ l ∈ range L, √((j : ℝ) + 1) / (√((l : ℝ) + 1) * ((j : ℝ) + l + 1)) ≤ 4 := by
  set g : ℕ → ℝ := fun l => √((j : ℝ) + 1) / (√((l : ℝ) + 1) * ((j : ℝ) + l + 1)) with hg
  have hg0 : ∀ l, 0 ≤ g l := fun l => by rw [hg]; positivity
  have hsj : 0 < √((j : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hb1 : ∀ l, g l ≤ 1 / √((j : ℝ) + 1) * (1 / √((l : ℝ) + 1)) := by
    intro l
    have hsl : 0 < √((l : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have ej := Real.sq_sqrt (show (0 : ℝ) ≤ j + 1 by positivity)
    rw [hg]
    simp only
    rw [div_le_iff₀ (by positivity)]
    have : 1 / √((j : ℝ) + 1) * (1 / √((l : ℝ) + 1)) * (√((l : ℝ) + 1) * ((j : ℝ) + l + 1))
        = ((j : ℝ) + l + 1) / √((j : ℝ) + 1) := by field_simp
    rw [this, le_div_iff₀ hsj]
    nlinarith [(by positivity : (0 : ℝ) ≤ l)]
  have hb2 : ∀ l, g l ≤ √((j : ℝ) + 1) * (1 / (((l : ℝ) + 1) * √((l : ℝ) + 1))) := by
    intro l
    have hsl : 0 < √((l : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    rw [hg]
    simp only
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left hsj.le (by positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [(by positivity : (0 : ℝ) ≤ j)]) hsl.le
  calc ∑ l ∈ range L, g l ≤ ∑ l ∈ range (j + 1 + L), g l :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) (fun l _ _ => hg0 l)
    _ = ∑ l ∈ range (j + 1), g l + ∑ l ∈ Ico (j + 1) (j + 1 + L), g l :=
        (sum_range_add_sum_Ico _ (by omega)).symm
    _ ≤ ∑ l ∈ range (j + 1), 1 / √((j : ℝ) + 1) * (1 / √((l : ℝ) + 1)) +
          ∑ l ∈ Ico (j + 1) (j + 1 + L),
            √((j : ℝ) + 1) * (1 / (((l : ℝ) + 1) * √((l : ℝ) + 1))) := by
        gcongr with l _ l _
        · exact hb1 l
        · exact hb2 l
    _ = 1 / √((j : ℝ) + 1) * ∑ l ∈ range (j + 1), 1 / √((l : ℝ) + 1) +
          √((j : ℝ) + 1) * ∑ l ∈ Ico (j + 1) (j + 1 + L),
            1 / (((l : ℝ) + 1) * √((l : ℝ) + 1)) := by
        rw [mul_sum, mul_sum]
    _ ≤ 1 / √((j : ℝ) + 1) * (2 * √((j : ℝ) + 1)) +
          √((j : ℝ) + 1) * (2 / √((j : ℝ) + 1)) := by
        gcongr
        · have := sum_inv_sqrt_le (j + 1)
          push_cast at this
          exact this
        · have h := sum_Ico_inv_pow_three_halves_le j (m := j + 1 + L) (by omega)
          have : 0 ≤ 2 / √(((j + 1 + L : ℕ) : ℝ)) := by positivity
          linarith
    _ = 4 := by field_simp; ring

/-- Schur test for the truncated Hilbert matrix: for nonnegative `a, b` and `λ > 0`,
`∑_{j,l ≤ n, j+l ≤ n} a_j b_l / (j+l+1) ≤ 2 (λ ∑ a_j² + λ⁻¹ ∑ b_l²)`. -/
theorem hilbert_schur_le (n : ℕ) (a b : ℕ → ℝ) (_ha : ∀ j, 0 ≤ a j) (_hb : ∀ l, 0 ≤ b l)
    {lam : ℝ} (hlam : 0 < lam) :
    ∑ j ∈ range (n + 1), ∑ l ∈ range (n + 1),
        (if j + l ≤ n then a j * b l / ((j : ℝ) + l + 1) else 0)
      ≤ 2 * (lam * ∑ j ∈ range (n + 1), a j ^ 2 + lam⁻¹ * ∑ l ∈ range (n + 1), b l ^ 2) := by
  set ρ : ℕ → ℕ → ℝ := fun j l => √((j : ℝ) + 1) / √((l : ℝ) + 1) with hρ
  have hρpos : ∀ j l, 0 < ρ j l := fun j l => by
    rw [hρ]; exact div_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))
  have hρinv : ∀ j l, (ρ j l)⁻¹ = ρ l j := fun j l => by rw [hρ]; simp only [inv_div]
  -- pointwise AM-GM
  have amgm : ∀ j l, a j * b l ≤ (lam * ρ j l * a j ^ 2 + (lam * ρ j l)⁻¹ * b l ^ 2) / 2 := by
    intro j l
    have hp : 0 < lam * ρ j l := mul_pos hlam (hρpos j l)
    have hq := mul_nonneg (inv_pos.2 hp).le (sq_nonneg (lam * ρ j l * a j - b l))
    have e : (lam * ρ j l)⁻¹ * (lam * ρ j l * a j - b l) ^ 2
        = lam * ρ j l * a j ^ 2 - 2 * (a j * b l) + (lam * ρ j l)⁻¹ * b l ^ 2 := by
      have h1 := (hρpos j l).ne'
      have h2 := hlam.ne'
      field_simp; ring
    rw [e] at hq
    linarith
  have hden : ∀ j l : ℕ, (0 : ℝ) < (j : ℝ) + l + 1 := fun j l => by positivity
  -- termwise bound
  have hterm : ∀ j l, (if j + l ≤ n then a j * b l / ((j : ℝ) + l + 1) else 0)
      ≤ lam * a j ^ 2 * (ρ j l / ((j : ℝ) + l + 1)) / 2 +
        lam⁻¹ * b l ^ 2 * (ρ l j / ((l : ℝ) + j + 1)) / 2 := by
    intro j l
    have h0 : 0 ≤ lam * a j ^ 2 * (ρ j l / ((j : ℝ) + l + 1)) / 2 +
        lam⁻¹ * b l ^ 2 * (ρ l j / ((l : ℝ) + j + 1)) / 2 := by
      have := hρpos j l; have := hρpos l j; positivity
    split_ifs
    · rw [div_le_iff₀ (hden j l)]
      have e : (lam * a j ^ 2 * (ρ j l / ((j : ℝ) + l + 1)) / 2 +
          lam⁻¹ * b l ^ 2 * (ρ l j / ((l : ℝ) + j + 1)) / 2) * ((j : ℝ) + l + 1)
          = (lam * ρ j l * a j ^ 2 + (lam * ρ j l)⁻¹ * b l ^ 2) / 2 := by
        rw [← hρinv j l]
        have h1 := hden j l
        have h2 : (l : ℝ) + j + 1 = (j : ℝ) + l + 1 := by ring
        rw [h2, mul_inv]
        field_simp
      rw [e]; exact amgm j l
    · exact h0
  have hrow : ∀ j : ℕ, ∑ l ∈ range (n + 1), ρ j l / ((j : ℝ) + l + 1) ≤ 4 := by
    intro j
    refine le_trans (le_of_eq ?_) (schur_row_le j (n + 1))
    refine sum_congr rfl (fun l _ => ?_)
    rw [hρ]; simp only; rw [div_div]
  have hcol : ∀ l : ℕ, ∑ j ∈ range (n + 1), ρ l j / ((l : ℝ) + j + 1) ≤ 4 := by
    intro l
    refine le_trans (le_of_eq ?_) (schur_row_le l (n + 1))
    refine sum_congr rfl (fun j _ => ?_)
    rw [hρ]; simp only; rw [div_div]
  calc _ ≤ ∑ j ∈ range (n + 1), ∑ l ∈ range (n + 1),
        (lam * a j ^ 2 * (ρ j l / ((j : ℝ) + l + 1)) / 2 +
          lam⁻¹ * b l ^ 2 * (ρ l j / ((l : ℝ) + j + 1)) / 2) := by
        gcongr with j _ l _; exact hterm j l
    _ = ∑ j ∈ range (n + 1), lam * a j ^ 2 *
            (∑ l ∈ range (n + 1), ρ j l / ((j : ℝ) + l + 1)) / 2 +
        ∑ l ∈ range (n + 1), lam⁻¹ * b l ^ 2 *
            (∑ j ∈ range (n + 1), ρ l j / ((l : ℝ) + j + 1)) / 2 := by
        simp_rw [sum_add_distrib]
        congr 1
        · refine sum_congr rfl (fun j _ => ?_)
          rw [mul_sum, sum_div]
        · rw [sum_comm]
          refine sum_congr rfl (fun l _ => ?_)
          rw [mul_sum, sum_div]
    _ ≤ ∑ j ∈ range (n + 1), lam * a j ^ 2 * 4 / 2 +
        ∑ l ∈ range (n + 1), lam⁻¹ * b l ^ 2 * 4 / 2 := by
        gcongr with j _ l _
        · exact hrow j
        · exact hcol l
    _ = 2 * (lam * ∑ j ∈ range (n + 1), a j ^ 2 + lam⁻¹ * ∑ l ∈ range (n + 1), b l ^ 2) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl (fun j _ => ?_)
        ring

end Schur

/-! ## Lower bound for factorizations of the Dirichlet kernel -/

section Factorization

/-- Pairing a factorization with the truncated Hilbert matrix. -/
theorem sum_hilbert_eq (n : ℕ) (u v : ℕ → ℂ) :
    ∑ j ∈ range (n + 1), ∑ l ∈ range (n + 1),
        (if j + l ≤ n then u j * v l / ((j : ℂ) + l + 1) else 0)
      = ∑ k ∈ range (n + 1), truncConv u v n k / ((k : ℂ) + 1) := by
  unfold truncConv
  have hk : ∀ k : ℕ, (∑ j ∈ range (n + 1), ∑ l ∈ range (n + 1),
      (if j + l = k then u j * v l else 0)) / ((k : ℂ) + 1)
      = ∑ j ∈ range (n + 1), ∑ l ∈ range (n + 1),
          (if j + l = k then u j * v l / ((j : ℂ) + l + 1) else 0) := by
    intro k
    rw [sum_div]
    refine sum_congr rfl (fun j _ => ?_)
    rw [sum_div]
    refine sum_congr rfl (fun l _ => ?_)
    split_ifs with h
    · rw [← h]; push_cast; ring_nf
    · simp
  rw [sum_congr rfl (fun k _ => hk k)]
  symm
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun l _ => ?_)
  rw [sum_ite_eq]
  simp only [mem_range, Nat.lt_succ_iff]

/-- **Every factorization costs a logarithm.** If `u, v` satisfy `(u * v)_k = 1` for
`0 ≤ k ≤ n` (truncated convolution), then `H_{n+1} ≤ 4 ‖u‖₂ ‖v‖₂`, where the norms are over
`[0, n]`. Hence the factorization constant in Hartz's Fourier-averaging proof of
Proposition 3.1 is at least `log(n+2)/4`. -/
theorem harmonic_le_four_mul_factorization (n : ℕ) (u v : ℕ → ℂ)
    (huv : ∀ k ∈ range (n + 1), truncConv u v n k = 1) :
    ((harmonic (n + 1) : ℚ) : ℝ) ≤
      4 * (√(∑ j ∈ range (n + 1), ‖u j‖ ^ 2) * √(∑ j ∈ range (n + 1), ‖v j‖ ^ 2)) := by
  set U := ∑ j ∈ range (n + 1), ‖u j‖ ^ 2 with hU
  set V := ∑ j ∈ range (n + 1), ‖v j‖ ^ 2 with hV
  -- the pairing equals `H_{n+1}`
  have hpair : ∑ j ∈ range (n + 1), ∑ l ∈ range (n + 1),
      (if j + l ≤ n then u j * v l / ((j : ℂ) + l + 1) else 0) = ((harmonic (n + 1) : ℚ) : ℂ) := by
    rw [sum_hilbert_eq, sum_congr rfl (fun k hk => by rw [huv k hk])]
    rw [harmonic]; push_cast
    refine sum_congr rfl (fun k _ => ?_)
    rw [one_div]
  -- modulus bound
  have habs : ((harmonic (n + 1) : ℚ) : ℝ) ≤
      ∑ j ∈ range (n + 1), ∑ l ∈ range (n + 1),
        (if j + l ≤ n then ‖u j‖ * ‖v l‖ / ((j : ℝ) + l + 1) else 0) := by
    have h0 : (0 : ℝ) ≤ ((harmonic (n + 1) : ℚ) : ℝ) := by
      exact_mod_cast (harmonic_pos (by omega)).le
    calc ((harmonic (n + 1) : ℚ) : ℝ) = ‖(((harmonic (n + 1) : ℚ) : ℂ))‖ := by
          rw [Complex.norm_ratCast, abs_of_nonneg h0]
      _ = ‖∑ j ∈ range (n + 1), ∑ l ∈ range (n + 1),
            (if j + l ≤ n then u j * v l / ((j : ℂ) + l + 1) else 0)‖ := by rw [hpair]
      _ ≤ ∑ j ∈ range (n + 1), ‖∑ l ∈ range (n + 1),
            (if j + l ≤ n then u j * v l / ((j : ℂ) + l + 1) else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ range (n + 1), ∑ l ∈ range (n + 1),
            ‖(if j + l ≤ n then u j * v l / ((j : ℂ) + l + 1) else 0)‖ := by
          gcongr with j _; exact norm_sum_le _ _
      _ = _ := by
          refine sum_congr rfl (fun j _ => sum_congr rfl (fun l _ => ?_))
          split_ifs
          · rw [norm_div, norm_mul]
            congr 1
            have : ((j : ℂ) + l + 1) = (((j : ℝ) + l + 1 : ℝ) : ℂ) := by push_cast; ring
            rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          · simp
  -- `U, V > 0`
  have hk0 := huv 0 (by simp)
  have hU0 : 0 < U := by
    by_contra hneg
    have hz : ∀ j ∈ range (n + 1), u j = 0 := by
      intro j hj
      have hle : ‖u j‖ ^ 2 ≤ U := single_le_sum (fun i _ => sq_nonneg ‖u i‖) hj
      have : ‖u j‖ ^ 2 ≤ 0 := by linarith
      have : ‖u j‖ = 0 := by nlinarith [norm_nonneg (u j)]
      exact norm_eq_zero.1 this
    apply one_ne_zero (α := ℂ)
    rw [← hk0]; unfold truncConv
    refine sum_eq_zero (fun j hj => sum_eq_zero (fun l _ => ?_))
    rw [hz j hj]; simp
  have hV0 : 0 < V := by
    by_contra hneg
    have hz : ∀ j ∈ range (n + 1), v j = 0 := by
      intro j hj
      have hle : ‖v j‖ ^ 2 ≤ V := single_le_sum (fun i _ => sq_nonneg ‖v i‖) hj
      have : ‖v j‖ ^ 2 ≤ 0 := by linarith
      have : ‖v j‖ = 0 := by nlinarith [norm_nonneg (v j)]
      exact norm_eq_zero.1 this
    apply one_ne_zero (α := ℂ)
    rw [← hk0]; unfold truncConv
    refine sum_eq_zero (fun j _ => sum_eq_zero (fun l hl => ?_))
    rw [hz l hl]; simp
  set lam := √V / √U with hlam
  have hsU : 0 < √U := Real.sqrt_pos.2 hU0
  have hsV : 0 < √V := Real.sqrt_pos.2 hV0
  have hlam0 : 0 < lam := div_pos hsV hsU
  have hS := hilbert_schur_le n (fun j => ‖u j‖) (fun l => ‖v l‖) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) hlam0
  have h1 : lam * U = √U * √V := by
    calc lam * U = √V / √U * (√U * √U) := by rw [Real.mul_self_sqrt hU0.le]
      _ = √U * √V := by field_simp
  have h2 : lam⁻¹ * V = √U * √V := by
    calc lam⁻¹ * V = √U / √V * (√V * √V) := by rw [Real.mul_self_sqrt hV0.le, hlam, inv_div]
      _ = √U * √V := by field_simp
  calc _ ≤ _ := habs
    _ ≤ _ := hS
    _ = 2 * (lam * U + lam⁻¹ * V) := rfl
    _ = 4 * (√U * √V) := by rw [h1, h2]; ring

/-- Logarithmic form: `log(n+2) ≤ 4 ‖u‖₂ ‖v‖₂` for every factorization `u * v = 1` on
`[0, n]`. -/
theorem log_le_four_mul_factorization (n : ℕ) (u v : ℕ → ℂ)
    (huv : ∀ k ∈ range (n + 1), truncConv u v n k = 1) :
    Real.log ((n : ℝ) + 2) ≤
      4 * (√(∑ j ∈ range (n + 1), ‖u j‖ ^ 2) * √(∑ j ∈ range (n + 1), ‖v j‖ ^ 2)) := by
  have h1 := harmonic_le_four_mul_factorization n u v huv
  have h2 := log_add_one_le_harmonic (n + 1)
  push_cast at h2
  have e : (n : ℝ) + 1 + 1 = n + 2 := by ring
  rw [e] at h2
  linarith

/-- Hartz's factorization `u = v = (c_l)` attains the lower bound up to constants:
`‖c‖₂² = K_{n+1} ≤ 4/3 + log(n)/3`. -/
theorem hartz_factorization_norm (n : ℕ) :
    √(∑ j ∈ range (n + 1), ‖hhLeft 0 j‖ ^ 2) * √(∑ j ∈ range (n + 1), ‖hhRight 0 j‖ ^ 2)
      = ((∑ l ∈ range (n + 1), cbc l ^ 2 : ℚ) : ℝ) := by
  have e1 : ∀ j, ‖hhLeft 0 j‖ ^ 2 = ((cbc j : ℚ) : ℝ) ^ 2 := by
    intro j; unfold hhLeft; simp
  have e2 : ∀ j, ‖hhRight 0 j‖ ^ 2 = ((cbc j : ℚ) : ℝ) ^ 2 := by
    intro j; unfold hhRight; simp
  simp_rw [e1, e2]
  rw [Real.mul_self_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]
  push_cast; rfl

end Factorization

/-! ## A nilpotent coordinate gives a degree-free bound -/

section Nilpotent

theorem supBound_mult_thd {B : ℕ} {μ : ℕ → ℂ} {L : ℝ} (hμ : IsMultiplier B μ L)
    {c : ℕ × ℕ × ℕ → ℂ} {S : ℝ} (hS : SupBound B c S) :
    SupBound B (fun t => μ t.2.2 * c t) (L * S) := by
  intro w₁ w₂ w₃ h₁ h₂ h₃
  have h := norm_sum_mult_le (box B) (fun t => t.2.2)
    (fun t ht => Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 (mem_product.1 ht).2).2)) hμ
    (fun t => c t * w₁ ^ t.1 * w₂ ^ t.2.1) (S := S) (fun v hv => by
      have := hS w₁ w₂ v h₁ h₂ hv
      unfold polyEval at this
      convert this using 2
      refine sum_congr rfl (fun t _ => ?_); ring) w₃ h₃
  unfold polyEval
  convert h using 2
  refine sum_congr rfl (fun t _ => ?_); ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Degree-free bound with a nilpotent coordinate** (Andô pair as hypothesis). If
`T₃ ^ (k+1) = 0`, `‖T₃‖ ≤ 1`, `T₃` commutes with `T₁, T₂` and `(T₁, T₂)` satisfies Andô's
inequality, then `‖p(T)‖ ≤ 2 K_{3k+3} ‖p‖_∞` for every polynomial `p` (any degree). -/
theorem norm_polyOp_le_of_pow_eq_zero {T₁ T₂ T₃ : E →L[ℂ] E} (h₃ : ‖T₃‖ ≤ 1)
    (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃) (hA : AndoPair T₁ T₂) {k : ℕ}
    (hk : T₃ ^ (k + 1) = 0) {B : ℕ} (c : ℕ × ℕ × ℕ → ℂ) {S : ℝ} (hS : SupBound B c S) :
    ‖polyOp B c T₁ T₂ T₃‖ ≤ 2 * ((∑ l ∈ range (3 * k + 3), cbc l ^ 2 : ℚ) : ℝ) * S := by
  set μ : ℕ → ℂ := fun j => (dlvpCoeff k (3 * k + 3) j : ℂ) with hμ
  have hmult : IsMultiplier B μ 2 := isMultiplier_dlvp B (by omega) (by omega)
  set c' : ℕ × ℕ × ℕ → ℂ := fun t => μ t.2.2 * c t with hc'
  have hS' : SupBound B c' (2 * S) := supBound_mult_thd hmult hS
  have hab : k < 3 * k + 3 := by omega
  have hband : ∀ t ∈ box B, c' t ≠ 0 → 0 ≤ t.2.2 ∧ t.2.2 ≤ 3 * k + 2 := by
    intro t _ ht
    refine ⟨Nat.zero_le _, ?_⟩
    by_contra hlt
    apply ht
    rw [hc']; simp only [hμ]
    rw [dlvpCoeff_eq_zero (by omega) hab]; simp
  have hbound := norm_polyOp_band_thd h₃ h₁₃ h₂₃ hA (m := 0) (n := 3 * k + 2) (q := 3 * k + 3)
    c' hband (by omega) hS'
  have heq : polyOp B c T₁ T₂ T₃ = polyOp B c' T₁ T₂ T₃ := by
    unfold polyOp
    refine sum_congr rfl (fun t _ => ?_)
    by_cases ht : t.2.2 ≤ k
    · rw [hc']; simp only [hμ]
      rw [dlvpCoeff_eq_one hab ht]; simp
    · have h0 : T₃ ^ t.2.2 = 0 := by
        obtain ⟨r, hr⟩ : ∃ r, t.2.2 = (k + 1) + r := ⟨t.2.2 - (k + 1), by omega⟩
        rw [hr, pow_add, hk, zero_mul]
      rw [h0]; simp
  rw [heq]
  calc _ ≤ _ := hbound
    _ = _ := by ring

/-- Logarithmic form: if `T₃ ^ (k+1) = 0` then
`‖p(T)‖ ≤ (8/3 + (2/3) log(3k+2)) ‖p‖_∞` for every polynomial `p`. -/
theorem norm_polyOp_le_of_pow_eq_zero_log {T₁ T₂ T₃ : E →L[ℂ] E} (h₃ : ‖T₃‖ ≤ 1)
    (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃) (hA : AndoPair T₁ T₂) {k : ℕ}
    (hk : T₃ ^ (k + 1) = 0) {B : ℕ} (c : ℕ × ℕ × ℕ → ℂ) {S : ℝ} (hS : SupBound B c S) :
    ‖polyOp B c T₁ T₂ T₃‖ ≤ (8 / 3 + 2 * Real.log (3 * k + 2) / 3) * S := by
  have h := norm_polyOp_le_of_pow_eq_zero h₃ h₁₃ h₂₃ hA hk c hS
  have hl := sum_sq_cbc_le_log (3 * k + 2)
  rw [show 3 * k + 2 + 1 = 3 * k + 3 by ring,
    show ((3 * k + 2 : ℕ) : ℝ) = 3 * (k : ℝ) + 2 by push_cast; ring] at hl
  have hS0 := hS.nonneg
  calc _ ≤ _ := h
    _ ≤ 2 * (4 / 3 + Real.log (3 * k + 2) / 3) * S := by gcongr
    _ = _ := by ring

/-- **Unconditional form.** For commuting contractions `T₁, T₂, T₃` on a complex Hilbert space
with `T₃ ^ (k+1) = 0`, every polynomial `p` of any degree satisfies
`‖p(T)‖ ≤ (8/3 + (2/3) log(3k+2)) sup_{D̄³}|p|`. (Andô's inequality for `(T₁, T₂)` is
`AndoDilationTheorem.andoPair`.) -/
theorem norm_polyOp_le_of_nilpotent {T₁ T₂ T₃ : E →L[ℂ] E} (h₁ : ‖T₁‖ ≤ 1) (h₂ : ‖T₂‖ ≤ 1)
    (h₃ : ‖T₃‖ ≤ 1) (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃) {k : ℕ}
    (hk : T₃ ^ (k + 1) = 0) {B : ℕ} (c : ℕ × ℕ × ℕ → ℂ) {S : ℝ} (hS : SupBound B c S) :
    ‖polyOp B c T₁ T₂ T₃‖ ≤ (8 / 3 + 2 * Real.log (3 * k + 2) / 3) * S :=
  norm_polyOp_le_of_pow_eq_zero_log h₃ h₁₃ h₂₃ (AndoDilationTheorem.andoPair h₁₂ h₁ h₂) hk c hS

end Nilpotent

/-! ## A strict contraction as one coordinate -/

section StrictContraction

/-- Cauchy coefficient estimate on the closed disc (discrete form, via roots of unity). -/
theorem norm_coeff_le_of_sup {n j : ℕ} (hj : j ≤ n) (D : ℕ → ℂ) {S : ℝ}
    (hS : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑ k ∈ range (n + 1), z ^ k * D k‖ ≤ S) : ‖D j‖ ≤ S := by
  set N := n + 1 with hNdef
  have hN0 : N ≠ 0 := by omega
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N hN0
  set ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζ1 : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hN0
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN0
  have hid : ∑ i ∈ range N, (ζ⁻¹ ^ j) ^ i * ∑ k ∈ range N, (ζ ^ i) ^ k * D k
      = (N : ℂ) * D j := by
    simp_rw [mul_sum]
    rw [sum_comm]
    have : ∀ k ∈ range N, ∑ i ∈ range N, (ζ⁻¹ ^ j) ^ i * ((ζ ^ i) ^ k * D k)
        = (if k = j then (N : ℂ) else 0) * D k := by
      intro k hk
      rw [← sum_pow_mul_inv_pow hζ (mem_range.1 hk) (by omega : j < N), sum_mul]
      refine sum_congr rfl (fun i _ => ?_)
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm k i]
      ring
    rw [sum_congr rfl this]
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq' (range N) j (fun k => (N : ℂ) * D k)]
    simp [mem_range]; omega
  have hb : ‖∑ i ∈ range N, (ζ⁻¹ ^ j) ^ i * ∑ k ∈ range N, (ζ ^ i) ^ k * D k‖ ≤ N * S := by
    calc _ ≤ ∑ i ∈ range N, ‖(ζ⁻¹ ^ j) ^ i * ∑ k ∈ range N, (ζ ^ i) ^ k * D k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ range N, S := by
          gcongr with i _
          rw [norm_mul, norm_pow, norm_pow, norm_inv, hζ1, inv_one, one_pow, one_pow, one_mul]
          exact hS _ (by rw [norm_pow, hζ1, one_pow])
      _ = N * S := by rw [sum_const, card_range, nsmul_eq_mul]
  rw [hid, norm_mul] at hb
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have : ‖(N : ℂ)‖ = N := by simp
  rw [this] at hb
  exact le_of_mul_le_mul_left hb hNpos

theorem sum_box_fiber {M : Type*} [AddCommMonoid M] (B : ℕ) (f : ℕ × ℕ × ℕ → M) :
    ∑ t ∈ box B, f t = ∑ j ∈ range (B + 1), ∑ t ∈ (box B).filter (fun t => t.2.2 = j), f t :=
  (sum_fiberwise_of_maps_to (g := fun t : ℕ × ℕ × ℕ => t.2.2)
    (fun _ ht => (mem_product.1 (mem_product.1 ht).2).2) f).symm

theorem dlvpCoeff_nonneg_le_one (a b k : ℕ) (hab : a < b) :
    0 ≤ dlvpCoeff a b k ∧ dlvpCoeff a b k ≤ 1 := by
  rcases le_or_gt k a with hk | hk
  · rw [dlvpCoeff_eq_one hab hk]; norm_num
  · unfold dlvpCoeff
    have hba : (0 : ℝ) < (b : ℝ) - a := by
      have : (a : ℝ) < b := by exact_mod_cast hab
      linarith
    rw [Nat.sub_eq_zero_of_le hk.le]
    push_cast
    rw [sub_zero]
    constructor
    · positivity
    · rw [div_le_one hba]
      rcases le_or_gt k b with hkb | hkb
      · rw [Nat.cast_sub hkb]
        have : (a : ℝ) < k := by exact_mod_cast hk
        linarith
      · rw [Nat.sub_eq_zero_of_le hkb.le]; push_cast; linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Degree-free bound when one coordinate is a strict contraction.** If `‖T₃‖ ≤ r < 1`,
`T₃` commutes with `T₁, T₂` and `(T₁, T₂)` satisfies Andô's inequality, then for every `k`
and every polynomial `p` (any degree),
`‖p(T)‖ ≤ (2 K_{3k+3} + r^{k+1}/(1-r)) ‖p‖_∞`. Choosing `k ≈ log(1/(1-r))/(1-r)` gives a
constant `O(log(1/(1-r)))`. -/
theorem norm_polyOp_le_of_norm_lt_one {T₁ T₂ T₃ : E →L[ℂ] E} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (h₃ : ‖T₃‖ ≤ r) (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃)
    (hA : AndoPair T₁ T₂) (k : ℕ) {B : ℕ} (c : ℕ × ℕ × ℕ → ℂ) {S : ℝ} (hS : SupBound B c S) :
    ‖polyOp B c T₁ T₂ T₃‖ ≤
      (2 * ((∑ l ∈ range (3 * k + 3), cbc l ^ 2 : ℚ) : ℝ) + r ^ (k + 1) / (1 - r)) * S := by
  set μ : ℕ → ℂ := fun j => (dlvpCoeff k (3 * k + 3) j : ℂ) with hμ
  have hab : k < 3 * k + 3 := by omega
  have hmult : IsMultiplier B μ 2 := isMultiplier_dlvp B (by omega) (by omega)
  set c' : ℕ × ℕ × ℕ → ℂ := fun t => μ t.2.2 * c t with hc'
  set c'' : ℕ × ℕ × ℕ → ℂ := fun t => (1 - μ t.2.2) * c t with hc''
  have hS0 := hS.nonneg
  have h₃' : ‖T₃‖ ≤ 1 := h₃.trans hr1.le
  -- the band-limited part
  have hS' : SupBound B c' (2 * S) := supBound_mult_thd hmult hS
  have hband : ∀ t ∈ box B, c' t ≠ 0 → 0 ≤ t.2.2 ∧ t.2.2 ≤ 3 * k + 2 := by
    intro t _ ht
    refine ⟨Nat.zero_le _, ?_⟩
    by_contra hlt
    apply ht
    rw [hc']; simp only [hμ]
    rw [dlvpCoeff_eq_zero (by omega) hab]; simp
  have h1 := norm_polyOp_band_thd h₃' h₁₃ h₂₃ hA (m := 0) (n := 3 * k + 2) (q := 3 * k + 3)
    c' hband (by omega) hS'
  -- the tail
  have hsplit : polyOp B c T₁ T₂ T₃ = polyOp B c' T₁ T₂ T₃ + polyOp B c'' T₁ T₂ T₃ := by
    rw [← polyOp_add]
    congr 1
    funext t
    rw [hc', hc'']; ring
  set X : ℕ × ℕ × ℕ → E →L[ℂ] E := fun t => T₁ ^ t.1 * T₂ ^ t.2.1 with hX
  set C : ℕ → E →L[ℂ] E := fun j =>
    ∑ t ∈ (box B).filter (fun t => t.2.2 = j), c t • X t with hC
  have htail_eq : polyOp B c'' T₁ T₂ T₃ =
      ∑ j ∈ range (B + 1), (1 - μ j) • (C j * T₃ ^ j) := by
    unfold polyOp
    rw [sum_box_fiber]
    refine sum_congr rfl (fun j _ => ?_)
    rw [hC]; simp only
    rw [sum_mul, smul_sum]
    refine sum_congr rfl (fun t ht => ?_)
    have htj : t.2.2 = j := (mem_filter.1 ht).2
    rw [hc'']; simp only
    rw [htj, smul_mul_assoc, smul_smul, hX]
  have hCj : ∀ j ∈ range (B + 1), ‖C j‖ ≤ S := by
    intro j hj
    refine ando_apply_sum hA _ c (fun t => t.1) (fun t => t.2.1) (fun w₁ w₂ hw₁ hw₂ => ?_)
    refine norm_coeff_le_of_sup (n := B) (Nat.lt_succ_iff.1 (mem_range.1 hj))
      (fun j => ∑ t ∈ (box B).filter (fun t => t.2.2 = j), c t * w₁ ^ t.1 * w₂ ^ t.2.1)
      (fun z hz => ?_)
    have := hS w₁ w₂ z hw₁ hw₂ hz
    unfold polyEval at this
    rw [sum_box_fiber] at this
    convert this using 2
    refine sum_congr rfl (fun j _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun t ht => ?_)
    rw [(mem_filter.1 ht).2]; ring
  have hterm : ∀ j ∈ range (B + 1),
      ‖(1 - μ j) • (C j * T₃ ^ j)‖ ≤ S * (if k < j then r ^ j else 0) := by
    intro j hj
    split_ifs with hkj
    · have hμ01 := dlvpCoeff_nonneg_le_one k (3 * k + 3) j hab
      have h1μ : ‖1 - μ j‖ ≤ 1 := by
        rw [hμ]; simp only
        have : (1 : ℂ) - (dlvpCoeff k (3 * k + 3) j : ℂ) = ((1 - dlvpCoeff k (3 * k + 3) j : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hμ01.1, hμ01.2]
      have hpow : ‖T₃ ^ j‖ ≤ r ^ j :=
        (norm_pow_le' T₃ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) h₃ j)
      calc ‖(1 - μ j) • (C j * T₃ ^ j)‖ = ‖1 - μ j‖ * ‖C j * T₃ ^ j‖ := norm_smul _ _
        _ ≤ 1 * (‖C j‖ * ‖T₃ ^ j‖) := by
            gcongr
            exact norm_mul_le _ _
        _ ≤ 1 * (S * r ^ j) := by
            gcongr
            exact hCj j hj
        _ = S * r ^ j := one_mul _
    · have hjk : j ≤ k := by omega
      rw [hμ]; simp only
      rw [dlvpCoeff_eq_one hab hjk]; simp
  have hgeom : ∑ j ∈ range (B + 1), (if k < j then r ^ j else 0) ≤ r ^ (k + 1) / (1 - r) := by
    rw [← sum_filter]
    calc ∑ j ∈ (range (B + 1)).filter (fun j => k < j), r ^ j
        ≤ ∑ j ∈ Ico (k + 1) (B + 1), r ^ j := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro j hj
            rw [mem_filter, mem_range] at hj
            rw [mem_Ico]; omega
          · intro j _ _; positivity
      _ ≤ r ^ (k + 1) / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 hr1
  have h2 : ‖polyOp B c'' T₁ T₂ T₃‖ ≤ S * (r ^ (k + 1) / (1 - r)) := by
    rw [htail_eq]
    calc _ ≤ ∑ j ∈ range (B + 1), ‖(1 - μ j) • (C j * T₃ ^ j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ range (B + 1), S * (if k < j then r ^ j else 0) := sum_le_sum hterm
      _ = S * ∑ j ∈ range (B + 1), (if k < j then r ^ j else 0) := by rw [mul_sum]
      _ ≤ S * (r ^ (k + 1) / (1 - r)) := by gcongr
  rw [hsplit]
  calc _ ≤ ‖polyOp B c' T₁ T₂ T₃‖ + ‖polyOp B c'' T₁ T₂ T₃‖ := norm_add_le _ _
    _ ≤ 2 * S * ((∑ l ∈ range (3 * k + 3), cbc l ^ 2 : ℚ) : ℝ) + S * (r ^ (k + 1) / (1 - r)) :=
        add_le_add h1 h2
    _ = _ := by ring

/-- Unconditional form for commuting contractions with `‖T₃‖ ≤ r < 1`. -/
theorem norm_polyOp_le_of_strict_contraction {T₁ T₂ T₃ : E →L[ℂ] E} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (h₁ : ‖T₁‖ ≤ 1) (h₂ : ‖T₂‖ ≤ 1) (h₃ : ‖T₃‖ ≤ r) (h₁₂ : Commute T₁ T₂)
    (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃) (k : ℕ) {B : ℕ} (c : ℕ × ℕ × ℕ → ℂ) {S : ℝ}
    (hS : SupBound B c S) :
    ‖polyOp B c T₁ T₂ T₃‖ ≤
      (2 * ((∑ l ∈ range (3 * k + 3), cbc l ^ 2 : ℚ) : ℝ) + r ^ (k + 1) / (1 - r)) * S :=
  norm_polyOp_le_of_norm_lt_one hr0 hr1 h₃ h₁₃ h₂₃ (AndoDilationTheorem.andoPair h₁₂ h₁ h₂) k c hS

end StrictContraction

end OperatorTheoryNotes.TridiskNilpotentAndFactorizationLowerBound
