import Mathlib

/-!
# Homogeneous von Neumann inequality on the tridisk with an explicit constant

Following M. Hartz, *Von Neumann's inequality on the polydisc*, Math. Ann. 391 (2025), no. 4, 5235–5264 (arXiv:2311.14548; result numbers as in arXiv v2),
`C(3,n)` denotes the best constant in `‖p(T)‖ ≤ C ‖p‖_{∞,𝔻³}` over homogeneous `p` of
degree `n` and commuting contraction triples `T`. Hartz (Remark 3.6(a)) records the explicit
bound `C(3,n) ≤ 49 √6 ≤ 121`.

Contents (all proofs complete; Andô's inequality enters only as the explicit hypothesis
`AndoPair`):

* `norm_opEval_le_of_factorization`: band-limited von Neumann inequality with operator
  coefficients on a Hilbert space, `‖∑_{k=m}^n A_k T^k‖ ≤ M ‖u‖₂ ‖v‖₂` for any `u, v` whose
  truncated convolution is `1` on `[m, n]`, `T` a contraction commuting with the `A_k`; the
  bound `M` is only needed at the `N`-th roots of unity (`N > 2n`). Proof: averaging
  `G_i P(ζ^i) H_i` over roots of unity, Cauchy–Schwarz, discrete Parseval.
* `norm_opEval_le_sqrt_ratio` (Hartz, Remark 2.7(3)) and `norm_opEval_le_hh`
  (Hartz, proof of Theorem 2.8, `h = g²`):
  `K(m,n) ≤ ∑_{l<q} (4^{-l} C(2l,l))²` whenever `n + 1 ≤ q (m + 1)`; the convolution identity
  is proved from `∑_{i+j=l} C(2i,i) C(2j,j) = 4^l` (`sum_antidiagonal_centralBinom`) via
  `PowerSeries.expand`.
* `norm_dlvp_multiplier_le`: the de la Vallée-Poussin multiplier (`1` on `[0,a]`, `0` on
  `[b,∞)`) has sup-norm at most `(b+a)/(b-a)` on vector-valued analytic polynomials
  (positivity of the sampled Fejér kernel).
* `norm_triOp_le_of_ando`: for commuting contractions `T₁, T₂, T₃` whose pairs satisfy
  Andô's inequality, `‖p(T)‖ ≤ tridiskConstant · sup_{𝔻̄³}|p|` for homogeneous `p` of degree
  `n ≥ 1`, with `tridiskConstant = 22951233041/2^30 < 21.38` (`tridiskConstant_lt`), via the
  splitting `p = (1-φ₁)p + φ₁(1-φ₂)p + φ₁φ₂p`.

Andô's theorem (every pair of commuting contractions satisfies von Neumann's inequality) is
not in Mathlib; `AndoPair` states its polynomial form and is assumed for the three pairs.
-/

open Finset ComplexConjugate

namespace OperatorTheoryNotes.TridiskHomogeneousVonNeumann

/-- Discrete orthogonality of characters on the `N`-th roots of unity. -/
theorem sum_pow_mul_inv_pow {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) {k s : ℕ}
    (hk : k < N) (hs : s < N) :
    ∑ i ∈ range N, (ζ ^ k * ζ⁻¹ ^ s) ^ i = if k = s then (N : ℂ) else 0 := by
  have hN : N ≠ 0 := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN
  split_ifs with h
  · subst h
    simp [inv_pow, mul_inv_cancel₀ (pow_ne_zero k hζ0)]
  · have hx1 : ζ ^ k * ζ⁻¹ ^ s ≠ 1 := by
      intro hx
      apply h
      apply hζ.pow_inj hk hs
      rw [inv_pow] at hx
      exact (mul_inv_eq_one₀ (pow_ne_zero _ hζ0)).1 hx
    rw [geom_sum_eq hx1, mul_pow, ← pow_mul, ← pow_mul, mul_comm k N, mul_comm s N,
      pow_mul, pow_mul, inv_pow, hζ.pow_eq_one]
    simp

theorem star_eq_inv_of_primitive {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : N ≠ 0) :
    star ζ = ζ⁻¹ := by
  have h1 : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hN
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN
  have : ζ * star ζ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj']
    push_cast; ring
  rw [h1] at this
  exact eq_inv_of_mul_eq_one_right (by simpa using this)

section CentralBinomial

open PowerSeries

/-- `∑_{i+j=l} C(2i,i) C(2j,j) = 4^l`. -/
theorem sum_antidiagonal_centralBinom (l : ℕ) :
    ∑ p ∈ antidiagonal l, p.1.centralBinom * p.2.centralBinom = 4 ^ l := by
  set S : ℕ → ℕ := fun l => ∑ p ∈ antidiagonal l, p.1.centralBinom * p.2.centralBinom with hS
  set W : ℕ → ℕ := fun l => ∑ p ∈ antidiagonal l, p.1 * (p.1.centralBinom * p.2.centralBinom)
    with hW
  have hsym : ∀ l, 2 * W l = l * S l := by
    intro l
    have hswap : W l = ∑ p ∈ antidiagonal l, p.2 * (p.1.centralBinom * p.2.centralBinom) := by
      simp only [hW]
      rw [← Finset.Nat.sum_antidiagonal_swap]
      refine sum_congr rfl (fun p _ => ?_)
      simp [Prod.swap, mul_comm]
    have : W l + W l = ∑ p ∈ antidiagonal l, (p.1 + p.2) * (p.1.centralBinom * p.2.centralBinom) := by
      calc W l + W l = W l + ∑ p ∈ antidiagonal l, p.2 * (p.1.centralBinom * p.2.centralBinom) := by
            rw [← hswap]
        _ = _ := by simp only [hW, ← sum_add_distrib, add_mul]
    rw [two_mul, this, hS]
    simp only [mul_sum]
    refine sum_congr rfl (fun p hp => ?_)
    rw [mem_antidiagonal.1 hp]
  have hstep : ∀ l, W (l + 1) = 4 * W l + 2 * S l := by
    intro l
    simp only [hW, hS]
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [zero_mul, zero_add, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun p _ => ?_)
    have h := Nat.succ_mul_centralBinom_succ p.1
    calc (p.1 + 1) * ((p.1 + 1).centralBinom * p.2.centralBinom)
        = ((p.1 + 1) * (p.1 + 1).centralBinom) * p.2.centralBinom := by ring
      _ = 2 * (2 * p.1 + 1) * p.1.centralBinom * p.2.centralBinom := by rw [h]
      _ = 4 * (p.1 * (p.1.centralBinom * p.2.centralBinom))
          + 2 * (p.1.centralBinom * p.2.centralBinom) := by ring
  have hrec : ∀ l, S (l + 1) = 4 * S l := by
    intro l
    have h1 := hsym (l + 1)
    have h2 := hsym l
    rw [hstep l] at h1
    have : (l + 1) * S (l + 1) = (l + 1) * (4 * S l) := by
      nlinarith
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos l) this
  show S l = 4 ^ l
  induction l with
  | zero => simp [hS]
  | succ l ih => rw [hrec, ih, pow_succ]; ring

/-- `c_l = 4^{-l} C(2l,l)`, the Taylor coefficients of `(1 - z)^{-1/2}`. -/
noncomputable def cbc (l : ℕ) : ℚ := (l.centralBinom : ℚ) / 4 ^ l

theorem cbc_nonneg (l : ℕ) : 0 ≤ cbc l := by unfold cbc; positivity

theorem sum_antidiagonal_cbc (l : ℕ) : ∑ p ∈ antidiagonal l, cbc p.1 * cbc p.2 = 1 := by
  have h : ∀ p ∈ antidiagonal l, cbc p.1 * cbc p.2
      = ((p.1.centralBinom * p.2.centralBinom : ℕ) : ℚ) / 4 ^ l := by
    intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    unfold cbc
    rw [← hp, pow_add]
    push_cast
    field_simp
  rw [sum_congr rfl h, ← sum_div, ← Nat.cast_sum, sum_antidiagonal_centralBinom]
  push_cast
  exact div_self (by positivity)


/-- The power series `∑ c_l z^l = (1 - z)^{-1/2}`. -/
noncomputable def sPS : PowerSeries ℚ := mk cbc

theorem sPS_mul_self_mul : sPS * sPS * (1 - X) = 1 := by
  have h1 : sPS * sPS = mk (fun _ => (1 : ℚ)) := by
    ext n
    rw [coeff_mul, coeff_mk]
    simp only [sPS, coeff_mk]
    exact sum_antidiagonal_cbc n
  rw [h1]
  ext n
  rw [mul_sub, mul_one, map_sub]
  rcases n with _ | n
  · simp [coeff_zero_mul_X]
  · rw [coeff_succ_mul_X, coeff_mk, coeff_mk, coeff_one]; simp

/-- Hartz's square root `u` with `u² = f`: `u = (m+1)^{1/2}·(expanded c) * (1 + z + … + z^m)`
(without the normalising factor). -/
noncomputable def hhU (M : ℕ) (hM : M ≠ 0) : PowerSeries ℚ :=
  expand M hM sPS * ∑ r ∈ range M, X ^ r

theorem coeff_geom (M p : ℕ) :
    coeff p (∑ r ∈ range M, (X : PowerSeries ℚ) ^ r) = if p < M then 1 else 0 := by
  rw [map_sum]
  simp_rw [coeff_X_pow]
  rw [sum_ite_eq (range M) p (fun _ => (1 : ℚ))]
  simp [mem_range]

theorem coeff_hhU (M : ℕ) (hM : M ≠ 0) (j : ℕ) : coeff j (hhU M hM) = cbc (j / M) := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM
  unfold hhU
  rw [coeff_mul]
  simp_rw [coeff_geom, coeff_expand]
  rw [sum_eq_single (M * (j / M), j % M)]
  · rw [ite_eq_left (Nat.dvd_mul_right M _), ite_eq_left (Nat.mod_lt j hMpos),
      Nat.mul_div_cancel_left _ hMpos, mul_one]
    simp [sPS, coeff_mk]
  · rintro ⟨p1, p2⟩ hp hne
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : M ∣ p1
    · by_cases h2 : p2 < M
      · exfalso
        apply hne
        obtain ⟨t, rfl⟩ := h1
        have hdiv : j / M = t := by
          rw [← hp, Nat.mul_add_div hMpos, Nat.div_eq_of_lt h2, add_zero]
        have hmod : j % M = p2 := by
          rw [← hp, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
        rw [hdiv, hmod]
      · simp [h2]
    · simp [h1]
  · intro h
    exfalso; apply h
    rw [HasAntidiagonal.mem_antidiagonal]
    exact Nat.div_add_mod j M

theorem hhU_sq_mul (M : ℕ) (hM : M ≠ 0) :
    hhU M hM * hhU M hM * (1 - X) = ∑ r ∈ range M, (X : PowerSeries ℚ) ^ r := by
  have hG := geom_sum_mul_neg (X : PowerSeries ℚ) M
  have hE : expand M hM sPS * expand M hM sPS * (1 - X ^ M) = 1 := by
    have := congrArg (expand M hM) sPS_mul_self_mul
    rw [map_mul, map_mul, map_sub, map_one, expand_X] at this
    exact this
  unfold hhU
  calc expand M hM sPS * (∑ r ∈ range M, (X : PowerSeries ℚ) ^ r) *
        (expand M hM sPS * ∑ r ∈ range M, (X : PowerSeries ℚ) ^ r) * (1 - X)
      = (expand M hM sPS * expand M hM sPS * (1 - X ^ M)) *
          ∑ r ∈ range M, (X : PowerSeries ℚ) ^ r := by
        rw [← hG]; ring
    _ = _ := by rw [hE, one_mul]

theorem coeff_hhU_sq (M : ℕ) (hM : M ≠ 0) (k : ℕ) :
    coeff k (hhU M hM * hhU M hM) = (min (k + 1) M : ℕ) := by
  have key : ∀ k, coeff k (hhU M hM * hhU M hM * (1 - X)) = if k < M then 1 else 0 := by
    intro k; rw [hhU_sq_mul, coeff_geom]
  induction k with
  | zero =>
    have := key 0
    rw [mul_sub, mul_one, map_sub, coeff_zero_mul_X, sub_zero] at this
    rw [this, ite_eq_left (Nat.pos_of_ne_zero hM)]
    have : min (0 + 1) M = 1 := by omega
    rw [this]; simp
  | succ k ih =>
    have := key (k + 1)
    rw [mul_sub, mul_one, map_sub, coeff_succ_mul_X, ih] at this
    by_cases h : k + 1 < M
    · rw [ite_eq_left h] at this
      have e : min (k + 1 + 1) M = min (k + 1) M + 1 := by omega
      rw [e, Nat.cast_add, Nat.cast_one]; linarith
    · rw [ite_eq_right h] at this
      have e : min (k + 1 + 1) M = min (k + 1) M := by omega
      rw [e]; linarith


theorem sum_antidiagonal_hh (M : ℕ) (hM : M ≠ 0) (k : ℕ) :
    ∑ p ∈ antidiagonal k, cbc (p.1 / M) * cbc (p.2 / M) = (min (k + 1) M : ℕ) := by
  rw [← coeff_hhU_sq M hM k, coeff_mul]
  simp_rw [coeff_hhU]

end CentralBinomial

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

theorem ofReal_norm_sq_eq_inner (x : E) : ((‖x‖ : ℝ) : ℂ) ^ 2 = ⟪x, x⟫ :=
  (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm

/-- Discrete Parseval identity for trigonometric polynomials with vector coefficients,
sampled at the `N`-th roots of unity (`n < N`). -/
theorem sum_norm_sq_trig {ω : ℂ} {N : ℕ} (hω : IsPrimitiveRoot ω N) {n : ℕ} (hn : n < N)
    (β : ℕ → ℂ) (e : ℕ → E) :
    ∑ i ∈ range N, ‖∑ j ∈ range (n + 1), (β j * (ω ^ j) ^ i) • e j‖ ^ 2
      = N * ∑ j ∈ range (n + 1), ‖β j‖ ^ 2 * ‖e j‖ ^ 2 := by
  have hN : N ≠ 0 := by omega
  have hstar := star_eq_inv_of_primitive hω hN
  apply Complex.ofReal_injective
  push_cast
  have key : ∀ i, ((‖∑ j ∈ range (n + 1), (β j * (ω ^ j) ^ i) • e j‖ : ℝ) : ℂ) ^ 2
      = ∑ j ∈ range (n + 1), ∑ l ∈ range (n + 1),
          (conj (β j) * β l * ⟪e j, e l⟫) * (ω ^ l * ω⁻¹ ^ j) ^ i := by
    intro i
    rw [ofReal_norm_sq_eq_inner, sum_inner]
    refine sum_congr rfl (fun j _ => ?_)
    rw [inner_sum]
    refine sum_congr rfl (fun l _ => ?_)
    rw [inner_smul_left, inner_smul_right, map_mul, map_pow, map_pow, starRingEnd_apply ω,
      hstar]
    ring
  simp_rw [key]
  rw [sum_comm]
  simp_rw [sum_comm (s := range N)]
  rw [mul_sum]
  refine sum_congr rfl (fun j hj => ?_)
  have hj' : j < N := by rw [mem_range] at hj; omega
  simp_rw [← mul_sum]
  have : ∀ l ∈ range (n + 1), (conj (β j) * β l * ⟪e j, e l⟫) *
      ∑ i ∈ range N, (ω ^ l * ω⁻¹ ^ j) ^ i
      = if j = l then (conj (β j) * β l * ⟪e j, e l⟫) * N else 0 := by
    intro l hl
    have hl' : l < N := by rw [mem_range] at hl; omega
    rw [sum_pow_mul_inv_pow hω hl' hj']
    by_cases h : j = l
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [sum_congr rfl this, sum_ite_eq]
  simp only [hj, ↓reduceIte]
  rw [← ofReal_norm_sq_eq_inner, ← Complex.conj_mul']
  ring

/-- An operator bound from a bound on matrix coefficients. -/
theorem opNorm_le_of_inner_le (X : E →L[ℂ] E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, ‖⟪X x, y⟫‖ ≤ C * ‖x‖ * ‖y‖) : ‖X‖ ≤ C := by
  refine X.opNorm_le_bound hC (fun x => ?_)
  have h1 := h x (X x)
  rw [← ofReal_norm_sq_eq_inner] at h1
  have h2 : ‖((‖X x‖ : ℝ) : ℂ) ^ 2‖ = ‖X x‖ ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  rw [h2] at h1
  rcases (norm_nonneg (X x)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

/-- Operator-coefficient polynomial `z ↦ ∑_{k=m}^n z^k A_k`. -/
noncomputable def opPoly (A : ℕ → E →L[ℂ] E) (m n : ℕ) (z : ℂ) : E →L[ℂ] E :=
  ∑ k ∈ Icc m n, z ^ k • A k

/-- Evaluation `∑_{k=m}^n A_k T^k` (composition, not tensor product). -/
noncomputable def opEval (A : ℕ → E →L[ℂ] E) (m n : ℕ) (T : E →L[ℂ] E) : E →L[ℂ] E :=
  ∑ k ∈ Icc m n, A k * T ^ k

/-- Fourier reproduction identity: averaging `G_i P(ζ^i) H_i` over the `N`-th roots of unity
recovers `∑ ĥ(k) A_k T^k` with `ĥ = u * v`; here it is normalised by `ĥ(k) = 1` on `[m,n]`. -/
theorem sum_factorization_eq (T : E →L[ℂ] E) (A : ℕ → E →L[ℂ] E) (hA : ∀ k, Commute T (A k))
    {m n : ℕ} (u v : ℕ → ℂ)
    (huv : ∀ k ∈ Icc m n,
      ∑ j ∈ range (n + 1), ∑ l ∈ range (n + 1), (if j + l = k then u j * v l else 0) = 1)
    {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : 2 * n < N) :
    ∑ i ∈ range N,
      (∑ j ∈ range (n + 1), (u j * (ζ⁻¹ ^ j) ^ i) • T ^ j) * opPoly A m n (ζ ^ i) *
        (∑ l ∈ range (n + 1), (v l * (ζ⁻¹ ^ l) ^ i) • T ^ l)
      = (N : ℂ) • opEval A m n T := by
  unfold opPoly opEval
  have expand : ∀ i,
      (∑ j ∈ range (n + 1), (u j * (ζ⁻¹ ^ j) ^ i) • T ^ j) *
          (∑ k ∈ Icc m n, (ζ ^ i) ^ k • A k) *
          (∑ l ∈ range (n + 1), (v l * (ζ⁻¹ ^ l) ^ i) • T ^ l)
        = ∑ k ∈ Icc m n, ∑ j ∈ range (n + 1), ∑ l ∈ range (n + 1),
            (u j * v l * (ζ ^ k * ζ⁻¹ ^ (j + l)) ^ i) • (A k * T ^ (j + l)) := by
    intro i
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun k _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun j _ => sum_congr rfl (fun l _ => ?_))
    rw [smul_mul_smul_comm, smul_mul_smul_comm]
    have hc : T ^ j * A k * T ^ l = A k * T ^ (j + l) := by
      rw [((hA k).pow_left j).eq, mul_assoc, ← pow_add]
    rw [hc]
    congr 1
    rw [pow_add, mul_pow, mul_pow, ← pow_mul ζ i k, ← pow_mul ζ k i, mul_comm i k]
    ring
  simp_rw [expand]
  rw [sum_comm]
  rw [smul_sum]
  refine sum_congr rfl (fun k hk => ?_)
  have hkn : k ≤ n := (mem_Icc.1 hk).2
  rw [sum_comm]
  simp_rw [sum_comm (s := range N) (t := range (n + 1))]
  have term : ∀ j ∈ range (n + 1), ∀ l ∈ range (n + 1),
      ∑ i ∈ range N, (u j * v l * (ζ ^ k * ζ⁻¹ ^ (j + l)) ^ i) • (A k * T ^ (j + l))
        = (N : ℂ) • ((if j + l = k then u j * v l else 0) • (A k * T ^ k)) := by
    intro j hj l hl
    rw [mem_range] at hj hl
    rw [← sum_smul, ← mul_sum, sum_pow_mul_inv_pow hζ (by omega) (by omega)]
    by_cases h : j + l = k
    · subst h; simp [smul_smul, mul_comm]
    · simp [h, Ne.symm h]
  rw [sum_congr rfl (fun j hj => sum_congr rfl (fun l hl => term j hj l hl))]
  simp_rw [← smul_sum, ← sum_smul]
  rw [huv k hk, one_smul]

theorem norm_pow_apply_le {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 1) (l : ℕ) (x : E) :
    ‖(T ^ l) x‖ ≤ ‖x‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', mul_apply_eq_comp]
    calc ‖T ((T ^ l) x)‖ ≤ ‖T‖ * ‖(T ^ l) x‖ := T.le_opNorm _
      _ ≤ 1 * ‖x‖ := mul_le_mul hT ih (norm_nonneg _) zero_le_one
      _ = ‖x‖ := one_mul _

theorem sum_norm_sq_trig_le {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 1) {ω : ℂ} {N : ℕ}
    (hω : IsPrimitiveRoot ω N) {n : ℕ} (hn : n < N) (β : ℕ → ℂ) (x : E) :
    ∑ i ∈ range N, ‖(∑ j ∈ range (n + 1), (β j * (ω ^ j) ^ i) • T ^ j) x‖ ^ 2
      ≤ N * ((∑ j ∈ range (n + 1), ‖β j‖ ^ 2) * ‖x‖ ^ 2) := by
  simp only [sum_apply, smul_apply]
  rw [sum_norm_sq_trig hω hn β (fun j => (T ^ j) x), sum_mul]
  gcongr with j hj
  exact norm_pow_apply_le hT j x

/-- **Band-limited von Neumann inequality with operator coefficients** (factorization form).
Let `T` be a contraction on a Hilbert space commuting with `A_m, …, A_n`, and let `u, v` be
sequences whose truncated convolution equals `1` on `[m, n]`. Then
`‖∑ A_k T^k‖ ≤ M (∑_{j ≤ n} |u_j|²)^{1/2} (∑_{j ≤ n} |v_j|²)^{1/2}`
whenever `‖∑ z^k A_k‖ ≤ M` at all `N`-th roots of unity `z`, `N > 2n`. -/
theorem norm_opEval_le_of_factorization [CompleteSpace E] {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 1)
    {A : ℕ → E →L[ℂ] E} (hA : ∀ k, Commute T (A k)) {m n : ℕ} (u v : ℕ → ℂ)
    (huv : ∀ k ∈ Icc m n,
      ∑ j ∈ range (n + 1), ∑ l ∈ range (n + 1), (if j + l = k then u j * v l else 0) = 1)
    {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : 2 * n < N) {M : ℝ}
    (hM : ∀ i ∈ range N, ‖opPoly A m n (ζ ^ i)‖ ≤ M) :
    ‖opEval A m n T‖ ≤
      M * (√(∑ j ∈ range (n + 1), ‖u j‖ ^ 2) * √(∑ j ∈ range (n + 1), ‖v j‖ ^ 2)) := by
  have hN0 : N ≠ 0 := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hn : n < N := by omega
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp; omega))
  set U := ∑ j ∈ range (n + 1), ‖u j‖ ^ 2 with hU
  set V := ∑ j ∈ range (n + 1), ‖v j‖ ^ 2 with hV
  have hU0 : 0 ≤ U := sum_nonneg (fun _ _ => by positivity)
  have hV0 : 0 ≤ V := sum_nonneg (fun _ _ => by positivity)
  refine opNorm_le_of_inner_le _ (by positivity) (fun x y => ?_)
  set G : ℕ → E →L[ℂ] E := fun i => ∑ j ∈ range (n + 1), (u j * (ζ⁻¹ ^ j) ^ i) • T ^ j
  set H : ℕ → E →L[ℂ] E := fun i => ∑ l ∈ range (n + 1), (v l * (ζ⁻¹ ^ l) ^ i) • T ^ l
  set P : ℕ → E →L[ℂ] E := fun i => opPoly A m n (ζ ^ i)
  have hid := sum_factorization_eq T A hA u v huv hζ hN
  have hstarG : ∀ i, star (G i) =
      ∑ j ∈ range (n + 1), (star (u j) * (ζ ^ j) ^ i) • (star T) ^ j := by
    intro i
    simp only [G, star_sum, star_smul, star_pow, star_mul, star_inv₀,
      star_eq_inv_of_primitive hζ hN0, inv_inv]
    refine sum_congr rfl (fun j _ => ?_)
    rw [mul_comm]
  have hstarT : ‖star T‖ ≤ 1 := by rw [norm_star]; exact hT
  -- the inner-product identity
  have hinner : (N : ℂ) * ⟪opEval A m n T x, y⟫ =
      ∑ i ∈ range N, ⟪P i (H i x), star (G i) y⟫ := by
    have h1 : ⟪((N : ℂ) • opEval A m n T) x, y⟫ = (N : ℂ) * ⟪opEval A m n T x, y⟫ := by
      rw [smul_apply, inner_smul_left]; simp
    rw [← h1, ← hid, sum_apply, sum_inner]
    refine sum_congr rfl (fun i _ => ?_)
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hbound : ‖(N : ℂ) * ⟪opEval A m n T x, y⟫‖
      ≤ M * (√(∑ i ∈ range N, ‖H i x‖ ^ 2) * √(∑ i ∈ range N, ‖star (G i) y‖ ^ 2)) := by
    rw [hinner]
    calc ‖∑ i ∈ range N, ⟪P i (H i x), star (G i) y⟫‖
        ≤ ∑ i ∈ range N, ‖⟪P i (H i x), star (G i) y⟫‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range N, M * (‖H i x‖ * ‖star (G i) y‖) := by
          gcongr with i hi
          calc ‖⟪P i (H i x), star (G i) y⟫‖ ≤ ‖P i (H i x)‖ * ‖star (G i) y‖ :=
                norm_inner_le_norm _ _
            _ ≤ (‖P i‖ * ‖H i x‖) * ‖star (G i) y‖ := by
                gcongr; exact (P i).le_opNorm _
            _ ≤ (M * ‖H i x‖) * ‖star (G i) y‖ := by gcongr; exact hM i hi
            _ = M * (‖H i x‖ * ‖star (G i) y‖) := by ring
      _ = M * ∑ i ∈ range N, ‖H i x‖ * ‖star (G i) y‖ := by rw [mul_sum]
      _ ≤ M * (√(∑ i ∈ range N, ‖H i x‖ ^ 2) * √(∑ i ∈ range N, ‖star (G i) y‖ ^ 2)) := by
          gcongr; exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hHx : ∑ i ∈ range N, ‖H i x‖ ^ 2 ≤ N * (V * ‖x‖ ^ 2) :=
    sum_norm_sq_trig_le hT hζ.inv hn v x
  have hGy : ∑ i ∈ range N, ‖star (G i) y‖ ^ 2 ≤ N * (U * ‖y‖ ^ 2) := by
    simp only [hstarG]
    have := sum_norm_sq_trig_le hstarT hζ hn (fun j => star (u j)) y
    simpa [norm_star] using this
  have hsq : √(N * (V * ‖x‖ ^ 2)) * √(N * (U * ‖y‖ ^ 2))
      = N * (√U * √V * ‖x‖ * ‖y‖) := by
    rw [Real.sqrt_mul hNpos.le, Real.sqrt_mul hV0, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_mul hNpos.le, Real.sqrt_mul hU0, Real.sqrt_sq (norm_nonneg _)]
    have := Real.mul_self_sqrt hNpos.le
    linear_combination (√U * √V * ‖x‖ * ‖y‖) * this
  have hfin : N * ‖⟪opEval A m n T x, y⟫‖ ≤ N * (M * (√U * √V) * ‖x‖ * ‖y‖) := by
    have e1 : ‖(N : ℂ) * ⟪opEval A m n T x, y⟫‖ = N * ‖⟪opEval A m n T x, y⟫‖ := by
      rw [norm_mul]; simp
    rw [← e1]
    calc _ ≤ _ := hbound
      _ ≤ M * (√(N * (V * ‖x‖ ^ 2)) * √(N * (U * ‖y‖ ^ 2))) := by
          gcongr
      _ = N * (M * (√U * √V) * ‖x‖ * ‖y‖) := by rw [hsq]; ring
  have := le_of_mul_le_mul_left hfin hNpos
  calc ‖⟪opEval A m n T x, y⟫‖ ≤ M * (√U * √V) * ‖x‖ * ‖y‖ := this
    _ = M * (√U * √V) * ‖x‖ * ‖y‖ := rfl

/-- Truncated convolution `∑_{j,l ≤ n, j + l = k} u_j v_l`. -/
def truncConv (u v : ℕ → ℂ) (n k : ℕ) : ℂ :=
  ∑ j ∈ range (n + 1), ∑ l ∈ range (n + 1), (if j + l = k then u j * v l else 0)

theorem truncConv_eq_sum_le (u v : ℕ → ℂ) {n k : ℕ} (hk : k ≤ n) :
    truncConv u v n k = ∑ j ∈ range (n + 1), (if j ≤ k then u j * v (k - j) else 0) := by
  unfold truncConv
  refine sum_congr rfl (fun j _ => ?_)
  by_cases hjk : j ≤ k
  · rw [ite_eq_left hjk]
    rw [sum_eq_single (k - j)]
    · rw [ite_eq_left (by omega)]
    · intro l _ hl; rw [ite_eq_right (by omega)]
    · intro h; exfalso; apply h; rw [mem_range]; omega
  · rw [ite_eq_right hjk]
    exact sum_eq_zero (fun l _ => by rw [ite_eq_right (by omega)])

/-- The elementary factorization `h = f g` with `f = (m+1)^{-1} ∑_{j ≤ m} z^j`,
`g = ∑_{j ≤ n} z^j` (Hartz, Remark 2.7(3)). -/
noncomputable def boxCoeff (m : ℕ) (j : ℕ) : ℂ := if j ≤ m then ((m : ℂ) + 1)⁻¹ else 0

theorem truncConv_box_one {m n k : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    truncConv (boxCoeff m) (fun _ => 1) n k = 1 := by
  rw [truncConv_eq_sum_le _ _ hkn]
  have : ∀ j ∈ range (n + 1), (if j ≤ k then boxCoeff m j * 1 else 0)
      = if j ∈ range (m + 1) then ((m : ℂ) + 1)⁻¹ else 0 := by
    intro j _
    unfold boxCoeff
    by_cases hj : j ≤ m
    · rw [ite_eq_left (by omega), ite_eq_left hj, ite_eq_left (by rw [mem_range]; omega), mul_one]
    · have h1 : j ∉ range (m + 1) := by rw [mem_range]; omega
      simp [h1, hj]
  rw [sum_congr rfl this, sum_ite_mem, inter_eq_right.2 (range_subset_range.2 (by omega)),
    sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp

theorem sum_norm_sq_boxCoeff {m n : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ range (n + 1), ‖boxCoeff m j‖ ^ 2 = ((m : ℝ) + 1)⁻¹ := by
  have : ∀ j ∈ range (n + 1), ‖boxCoeff m j‖ ^ 2
      = if j ∈ range (m + 1) then (((m : ℝ) + 1)⁻¹) ^ 2 else 0 := by
    intro j _
    unfold boxCoeff
    by_cases hj : j ≤ m
    · rw [ite_eq_left hj, ite_eq_left (by rw [mem_range]; omega)]
      rw [norm_inv]
      congr 2
      have : ((m : ℂ) + 1) = ((m + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    · rw [ite_eq_right hj, ite_eq_right (by rw [mem_range]; omega)]; simp
  rw [sum_congr rfl this, sum_ite_mem, inter_eq_right.2 (range_subset_range.2 (by omega)),
    sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp

theorem sum_norm_sq_one (n : ℕ) :
    ∑ j ∈ range (n + 1), ‖(fun _ : ℕ => (1 : ℂ)) j‖ ^ 2 = (n : ℝ) + 1 := by
  simp

/-- **Hartz, Remark 2.7(3)**: `K(m,n) ≤ ((n+1)/(m+1))^{1/2}` (discrete-sample form). -/
theorem norm_opEval_le_sqrt_ratio [CompleteSpace E] {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 1)
    {A : ℕ → E →L[ℂ] E} (hA : ∀ k, Commute T (A k)) {m n : ℕ} (hmn : m ≤ n)
    {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : 2 * n < N) {M : ℝ}
    (hM : ∀ i ∈ range N, ‖opPoly A m n (ζ ^ i)‖ ≤ M) :
    ‖opEval A m n T‖ ≤ M * √(((n : ℝ) + 1) / ((m : ℝ) + 1)) := by
  have h := norm_opEval_le_of_factorization hT hA (boxCoeff m) (fun _ => 1)
    (fun k hk => truncConv_box_one (mem_Icc.1 hk).1 (mem_Icc.1 hk).2) hζ hN hM
  rw [sum_norm_sq_boxCoeff hmn, sum_norm_sq_one, ← Real.sqrt_mul (by positivity)] at h
  convert h using 3
  field_simp

/-- Left factor of Hartz's factorization `h = g²`, normalised: `c_{⌊j/(m+1)⌋}/(m+1)`. -/
noncomputable def hhLeft (m j : ℕ) : ℂ := ((cbc (j / (m + 1)) : ℚ) : ℂ) / ((m : ℂ) + 1)

/-- Right factor of Hartz's factorization: `c_{⌊j/(m+1)⌋}`. -/
noncomputable def hhRight (m j : ℕ) : ℂ := ((cbc (j / (m + 1)) : ℚ) : ℂ)

theorem truncConv_hh {m n k : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    truncConv (hhLeft m) (hhRight m) n k = 1 := by
  rw [truncConv_eq_sum_le _ _ hkn, ← sum_filter]
  have hf : (range (n + 1)).filter (fun j => j ≤ k) = range (k + 1) := by
    ext j; simp only [mem_filter, mem_range]; omega
  rw [hf]
  have h1 := sum_antidiagonal_hh (m + 1) (by omega) k
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
  have hmin : min (k + 1) (m + 1) = m + 1 := by omega
  rw [hmin] at h1
  unfold hhLeft hhRight
  have : ∑ j ∈ range (k + 1), ((cbc (j / (m + 1)) : ℚ) : ℂ) / ((m : ℂ) + 1) *
      ((cbc ((k - j) / (m + 1)) : ℚ) : ℂ)
      = (((∑ j ∈ range (k + 1), cbc (j / (m + 1)) * cbc ((k - j) / (m + 1)) : ℚ)) : ℂ) /
          ((m : ℂ) + 1) := by
    push_cast
    rw [sum_div]
    refine sum_congr rfl (fun j _ => ?_)
    ring
  rw [this, h1]
  push_cast
  have hne : (m : ℂ) + 1 ≠ 0 := by
    have : ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (Nat.succ_ne_zero m)
  exact div_self hne

theorem sum_sq_cbc_block (M : ℕ) (hM : 0 < M) (q : ℕ) :
    ∑ j ∈ range (q * M), cbc (j / M) ^ 2 = M * ∑ l ∈ range q, cbc l ^ 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    have : ∀ x ∈ range M, cbc ((q * M + x) / M) ^ 2 = cbc q ^ 2 := by
      intro x hx
      rw [mem_range] at hx
      rw [mul_comm q M, Nat.mul_add_div hM, Nat.div_eq_of_lt hx, add_zero]
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]

theorem norm_sq_ratCast (x : ℚ) : ‖((x : ℚ) : ℂ)‖ ^ 2 = ((x : ℝ)) ^ 2 := by
  rw [Complex.norm_ratCast, sq_abs]

/-- **Hartz's sharp band-limited bound** (proof of Theorem 2.8, `h = g²`): if
`n + 1 ≤ q (m + 1)` then `K(m,n) ≤ ∑_{l<q} (4^{-l} C(2l,l))²`. -/
theorem norm_opEval_le_hh [CompleteSpace E] {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 1)
    {A : ℕ → E →L[ℂ] E} (hA : ∀ k, Commute T (A k)) {m n : ℕ} {q : ℕ}
    (hq : n + 1 ≤ q * (m + 1))
    {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : 2 * n < N) {M : ℝ}
    (hM : ∀ i ∈ range N, ‖opPoly A m n (ζ ^ i)‖ ≤ M) :
    ‖opEval A m n T‖ ≤ M * ((∑ l ∈ range q, cbc l ^ 2 : ℚ) : ℝ) := by
  have h := norm_opEval_le_of_factorization hT hA (hhLeft m) (hhRight m)
    (fun k hk => truncConv_hh (mem_Icc.1 hk).1 (mem_Icc.1 hk).2) hζ hN hM
  have hM0 : 0 ≤ M := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · omega
    · exact (norm_nonneg _).trans (hM 0 (by simp; omega))
  set R : ℝ := ∑ j ∈ range (n + 1), ((cbc (j / (m + 1)) : ℚ) : ℝ) ^ 2 with hR
  have hR0 : 0 ≤ R := sum_nonneg (fun _ _ => by positivity)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hL : ∑ j ∈ range (n + 1), ‖hhLeft m j‖ ^ 2 = R / ((m : ℝ) + 1) ^ 2 := by
    rw [hR, sum_div]
    refine sum_congr rfl (fun j _ => ?_)
    unfold hhLeft
    rw [norm_div, div_pow, norm_sq_ratCast]
    congr 1
    have : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm1]
  have hRt : ∑ j ∈ range (n + 1), ‖hhRight m j‖ ^ 2 = R := by
    rw [hR]; refine sum_congr rfl (fun j _ => ?_); unfold hhRight; rw [norm_sq_ratCast]
  rw [hL, hRt, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hm1.le, div_mul_eq_mul_div,
    Real.mul_self_sqrt hR0] at h
  have hRle : R ≤ ((m : ℝ) + 1) * ((∑ l ∈ range q, cbc l ^ 2 : ℚ) : ℝ) := by
    have hblock := sum_sq_cbc_block (m + 1) (by omega) q
    have hsub : R ≤ ((∑ j ∈ range (q * (m + 1)), cbc (j / (m + 1)) ^ 2 : ℚ) : ℝ) := by
      rw [hR]; push_cast
      exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hq)
        (fun _ _ _ => by positivity)
    rw [hblock] at hsub
    push_cast at hsub ⊢
    exact hsub
  calc ‖opEval A m n T‖ ≤ M * (R / ((m : ℝ) + 1)) := h
    _ ≤ M * ((∑ l ∈ range q, cbc l ^ 2 : ℚ) : ℝ) := by
        gcongr
        rw [div_le_iff₀ hm1]; linarith

/-- Band-limited bound for an operator sum `∑_t e_t X_t T^{κ_t}` whose exponents of `T` lie in
`[m, n]` and whose coefficients `X_t` commute with `T` (fibrewise regrouping of
`norm_opEval_le_hh`). The scalar hypothesis is required on the unit circle only. -/
theorem norm_sum_le_of_band [CompleteSpace E] {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 1) {ι : Type*}
    (s : Finset ι) (e : ι → ℂ) (X : ι → E →L[ℂ] E) (hX : ∀ t ∈ s, Commute T (X t))
    (κ : ι → ℕ) {m n q : ℕ} (hκ : ∀ t ∈ s, e t ≠ 0 → m ≤ κ t ∧ κ t ≤ n)
    (hq : n + 1 ≤ q * (m + 1)) {S : ℝ}
    (hS : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ t ∈ s, (e t * z ^ κ t) • X t‖ ≤ S) :
    ‖∑ t ∈ s, e t • (X t * T ^ κ t)‖ ≤ S * ((∑ l ∈ range q, cbc l ^ 2 : ℚ) : ℝ) := by
  classical
  set s' := s.filter (fun t => e t ≠ 0) with hs'
  have hmaps : ∀ t ∈ s', κ t ∈ Icc m n := by
    intro t ht
    rw [hs', mem_filter] at ht
    exact mem_Icc.2 (hκ t ht.1 ht.2)
  set A : ℕ → E →L[ℂ] E := fun k => ∑ t ∈ s'.filter (fun t => κ t = k), e t • X t with hAdef
  have hA : ∀ k, Commute T (A k) := by
    intro k
    refine Commute.sum_right _ _ _ (fun t ht => ?_)
    have ht' : t ∈ s := (mem_filter.1 (mem_filter.1 ht).1).1
    exact (hX t ht').smul_right _
  have hEval : opEval A m n T = ∑ t ∈ s, e t • (X t * T ^ κ t) := by
    unfold opEval
    rw [← sum_filter_of_ne (p := fun t => e t ≠ 0) (fun t _ h => by
      intro h0; apply h; rw [h0, zero_smul])]
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl (fun k _ => ?_)
    simp only [hAdef, sum_mul]
    refine sum_congr rfl (fun t ht => ?_)
    rw [(mem_filter.1 ht).2, smul_mul_assoc]
  have hPoly : ∀ z, opPoly A m n z = ∑ t ∈ s, (e t * z ^ κ t) • X t := by
    intro z
    unfold opPoly
    rw [← sum_filter_of_ne (p := fun t => e t ≠ 0) (fun t _ h => by
      intro h0; apply h; rw [h0, zero_mul, zero_smul])]
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl (fun k _ => ?_)
    simp only [hAdef, smul_sum]
    refine sum_congr rfl (fun t ht => ?_)
    rw [(mem_filter.1 ht).2, smul_smul, mul_comm]
  set N := 2 * n + 1
  have hN0 : N ≠ 0 := by omega
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N hN0
  have h := norm_opEval_le_hh hT hA hq hζ (by omega) (M := S) (fun i _ => by
    rw [hPoly]
    apply hS
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hN0, one_pow])
  rwa [hEval] at h

end Hilbert

section Fejer

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Sampled Fejér kernel `F_b(ζ^i) = b⁻¹ |∑_{j<b} ζ^{ij}|² ≥ 0`. -/
noncomputable def fejerWeight (ζ : ℂ) (b i : ℕ) : ℝ := ‖∑ j ∈ range b, (ζ ^ j) ^ i‖ ^ 2 / b

theorem fejerWeight_nonneg (ζ : ℂ) (b i : ℕ) : 0 ≤ fejerWeight ζ b i := by
  unfold fejerWeight; positivity

theorem fejerWeight_ofReal {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : N ≠ 0) (b i : ℕ) :
    ((fejerWeight ζ b i : ℝ) : ℂ) =
      (b : ℂ)⁻¹ * ∑ j ∈ range b, ∑ j' ∈ range b, (ζ ^ j * ζ⁻¹ ^ j') ^ i := by
  unfold fejerWeight
  push_cast
  rw [← Complex.mul_conj', map_sum, sum_mul_sum, div_eq_inv_mul]
  congr 1
  refine sum_congr rfl (fun j _ => sum_congr rfl (fun j' _ => ?_))
  rw [map_pow, map_pow, starRingEnd_apply, star_eq_inv_of_primitive hζ hN, mul_pow]

theorem card_pairs_diff (b k : ℕ) :
    ∑ j ∈ range b, ∑ j' ∈ range b, (if j = j' + k then (1 : ℂ) else 0) = ((b - k : ℕ) : ℂ) := by
  rw [sum_comm]
  have : ∀ j' ∈ range b, ∑ j ∈ range b, (if j = j' + k then (1 : ℂ) else 0)
      = if j' ∈ range (b - k) then 1 else 0 := by
    intro j' hj'
    rw [sum_ite_eq' (range b) (j' + k) (fun _ => (1 : ℂ))]
    simp only [mem_range] at hj' ⊢
    by_cases h : j' + k < b
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [sum_congr rfl this, sum_ite_mem, inter_eq_right.2 (range_subset_range.2 (by omega)),
    sum_const, card_range]
  simp

/-- Fejér reproduction formula on the `N`-th roots of unity (`b + n ≤ N`). -/
theorem fejer_reproduce {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) {b n : ℕ}
    (hbn : b + n ≤ N) (c : ℕ → X) (z : ℂ) :
    ∑ i ∈ range N, ((fejerWeight ζ b i : ℝ) : ℂ) •
        ∑ k ∈ range (n + 1), ((ζ⁻¹ ^ k) ^ i * z ^ k) • c k
      = (N : ℂ) • ∑ k ∈ range (n + 1), (((b - k : ℕ) : ℂ) / b * z ^ k) • c k := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp [fejerWeight]
  have hN : N ≠ 0 := by omega
  simp_rw [fejerWeight_ofReal hζ hN, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl (fun k hk => ?_)
  rw [mem_range] at hk
  have hterm : ∀ i ∈ range N,
      ((b : ℂ)⁻¹ * ∑ j ∈ range b, ∑ j' ∈ range b, (ζ ^ j * ζ⁻¹ ^ j') ^ i) *
          ((ζ⁻¹ ^ k) ^ i * z ^ k)
        = (b : ℂ)⁻¹ * z ^ k * ∑ j ∈ range b, ∑ j' ∈ range b, (ζ ^ j * ζ⁻¹ ^ (j' + k)) ^ i := by
    intro i _
    simp only [mul_sum, sum_mul]
    refine sum_congr rfl (fun j _ => sum_congr rfl (fun j' _ => ?_))
    rw [pow_add, mul_pow, mul_pow, mul_pow]
    ring
  rw [← sum_smul, sum_congr rfl hterm, ← mul_sum]
  congr 1
  rw [sum_comm]
  simp_rw [sum_comm (s := range N) (t := range b)]
  have hin : ∀ j ∈ range b, ∀ j' ∈ range b,
      ∑ i ∈ range N, (ζ ^ j * ζ⁻¹ ^ (j' + k)) ^ i = (N : ℂ) * (if j = j' + k then 1 else 0) := by
    intro j hj j' hj'
    rw [mem_range] at hj hj'
    rw [sum_pow_mul_inv_pow hζ (by omega) (by omega)]
    split_ifs <;> simp
  rw [sum_congr rfl (fun j hj => sum_congr rfl (fun j' hj' => hin j hj j' hj'))]
  simp_rw [← mul_sum]
  rw [card_pairs_diff]
  ring

theorem sum_fejerWeight {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) {b : ℕ} (hb : 0 < b)
    (hbN : b ≤ N) : ∑ i ∈ range N, fejerWeight ζ b i = N := by
  have h := fejer_reproduce (X := ℂ) hζ (n := 0) (b := b) (by omega) (fun _ => 1) 1
  simp only [zero_add, range_one, sum_singleton, pow_zero, one_pow, mul_one, smul_eq_mul,
    Nat.sub_zero] at h
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [div_self hb', mul_one] at h
  exact_mod_cast h

/-- Multiplier of de la Vallée-Poussin type: `1` on `[0,a]`, `0` on `[b,∞)`, affine between. -/
noncomputable def dlvpCoeff (a b k : ℕ) : ℝ := (((b - k : ℕ) : ℝ) - ((a - k : ℕ) : ℝ)) / (b - a)

theorem dlvpCoeff_eq_one {a b k : ℕ} (hab : a < b) (hk : k ≤ a) : dlvpCoeff a b k = 1 := by
  unfold dlvpCoeff
  have hba : ((b : ℝ) - a) ≠ 0 := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  rw [div_eq_one_iff_eq hba]
  push_cast [show k ≤ b by omega, hk]
  ring

theorem dlvpCoeff_eq_zero {a b k : ℕ} (hk : b ≤ k) (hab : a < b) : dlvpCoeff a b k = 0 := by
  unfold dlvpCoeff
  rw [Nat.sub_eq_zero_of_le hk, Nat.sub_eq_zero_of_le (by omega)]
  simp

/-- **Sup-norm bound for the de la Vallée-Poussin multiplier** on vector-valued analytic
polynomials: the multiplier with coefficients `dlvpCoeff a b k` has norm at most
`(b + a)/(b - a)` on the closed disc (positivity of the Fejér kernel). -/
theorem norm_dlvp_multiplier_le {a b n : ℕ} (hab : a < b) (c : ℕ → X) {S : ℝ}
    (hS : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖∑ k ∈ range (n + 1), w ^ k • c k‖ ≤ S) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖∑ k ∈ range (n + 1), ((dlvpCoeff a b k : ℂ) * z ^ k) • c k‖
      ≤ ((b : ℝ) + a) / ((b : ℝ) - a) * S := by
  set N := b + n + 1 with hNdef
  have hN : N ≠ 0 := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  set ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by simp))
  have hba : (0 : ℝ) < (b : ℝ) - a := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  have hb0 : (b : ℝ) ≠ 0 := by
    have : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    exact this.ne'
  set q : ℕ → X := fun i => ∑ k ∈ range (n + 1), ((ζ⁻¹ ^ k) ^ i * z ^ k) • c k
  have hq : ∀ i, ‖q i‖ ≤ S := by
    intro i
    have hw : ‖ζ⁻¹ ^ i * z‖ ≤ 1 := by
      rw [norm_mul, norm_pow, norm_inv,
        Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hN, inv_one, one_pow, one_mul]
      exact hz
    have := hS _ hw
    convert this using 2
    refine sum_congr rfl (fun k _ => ?_)
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i k]
  have hFb := fejer_reproduce hζ (b := b) (n := n) (by omega) c z
  have hFa := fejer_reproduce hζ (b := a) (n := n) (by omega) c z
  -- the multiplier as a signed combination of the two Fejér means
  have hcomb : (N : ℂ) • ∑ k ∈ range (n + 1), ((dlvpCoeff a b k : ℂ) * z ^ k) • c k
      = ((b : ℂ) / ((b : ℂ) - a)) • ((N : ℂ) • ∑ k ∈ range (n + 1),
            (((b - k : ℕ) : ℂ) / b * z ^ k) • c k)
        - ((a : ℂ) / ((b : ℂ) - a)) • ((N : ℂ) • ∑ k ∈ range (n + 1),
            (((a - k : ℕ) : ℂ) / a * z ^ k) • c k) := by
    have hba' : ((b : ℂ) - a) ≠ 0 := by
      have : ((b : ℂ) - a) = (((b : ℝ) - a : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact_mod_cast hba.ne'
    simp only [smul_sum, smul_smul, ← sum_sub_distrib, ← sub_smul]
    refine sum_congr rfl (fun k _ => ?_)
    congr 1
    unfold dlvpCoeff
    have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      simp only [Nat.zero_sub, CharP.cast_eq_zero, sub_zero, zero_div, zero_mul]
      push_cast
      field_simp
    · have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      push_cast
      field_simp
  have key : (N : ℝ) * ‖∑ k ∈ range (n + 1), ((dlvpCoeff a b k : ℂ) * z ^ k) • c k‖
      ≤ (N : ℝ) * (((b : ℝ) + a) / ((b : ℝ) - a) * S) := by
    have e1 : (N : ℝ) * ‖∑ k ∈ range (n + 1), ((dlvpCoeff a b k : ℂ) * z ^ k) • c k‖
        = ‖(N : ℂ) • ∑ k ∈ range (n + 1), ((dlvpCoeff a b k : ℂ) * z ^ k) • c k‖ := by
      rw [norm_smul]; simp
    rw [e1, hcomb, ← hFb, ← hFa]
    have bound : ∀ (d : ℕ), 0 < d → d ≤ N →
        ‖∑ i ∈ range N, ((fejerWeight ζ d i : ℝ) : ℂ) • q i‖ ≤ N * S := by
      intro d hd hdN
      calc _ ≤ ∑ i ∈ range N, ‖((fejerWeight ζ d i : ℝ) : ℂ) • q i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ range N, fejerWeight ζ d i * S := by
            gcongr with i _
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (fejerWeight_nonneg _ _ _)]
            exact mul_le_mul_of_nonneg_left (hq i) (fejerWeight_nonneg _ _ _)
        _ = N * S := by rw [← sum_mul, sum_fejerWeight hζ hd hdN]
    have nb : ‖(b : ℂ) / ((b : ℂ) - a)‖ = (b : ℝ) / ((b : ℝ) - a) := by
      have : (b : ℂ) / ((b : ℂ) - a) = (((b : ℝ) / ((b : ℝ) - a) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have na : ‖(a : ℂ) / ((b : ℂ) - a)‖ = (a : ℝ) / ((b : ℝ) - a) := by
      have : (a : ℂ) / ((b : ℂ) - a) = (((a : ℝ) / ((b : ℝ) - a) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ ‖((b : ℂ) / ((b : ℂ) - a)) • ∑ i ∈ range N, ((fejerWeight ζ b i : ℝ) : ℂ) • q i‖
          + ‖((a : ℂ) / ((b : ℂ) - a)) • ∑ i ∈ range N, ((fejerWeight ζ a i : ℝ) : ℂ) • q i‖ :=
          norm_sub_le _ _
      _ ≤ (b : ℝ) / ((b : ℝ) - a) * (N * S) + (a : ℝ) / ((b : ℝ) - a) * (N * S) := by
          rw [norm_smul, norm_smul, nb, na]
          gcongr
          · exact bound b (by omega) (by omega)
          · rcases Nat.eq_zero_or_pos a with ha | ha
            · subst ha; simp [fejerWeight]; positivity
            · exact bound a ha (by omega)
      _ = (N : ℝ) * (((b : ℝ) + a) / ((b : ℝ) - a) * S) := by
          field_simp
  exact le_of_mul_le_mul_left key hNpos

theorem dlvp_ratio_le_two {a b : ℕ} (hb : 0 < b) (h3 : 3 * a ≤ b) :
    ((b : ℝ) + a) / ((b : ℝ) - a) ≤ 2 := by
  have h3' : 3 * (a : ℝ) ≤ b := by exact_mod_cast h3
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ (by linarith)]
  linarith

end Fejer

section Constants

theorem sum_sq_cbc_nine :
    ∑ l ∈ range 9, cbc l ^ 2 = (1886504905 : ℚ) / 1073741824 := by
  simp only [sum_range_succ, range_zero, sum_empty, cbc]
  have h0 : Nat.centralBinom 0 = 1 := by decide
  have h1 : Nat.centralBinom 1 = 2 := by decide
  have h2 : Nat.centralBinom 2 = 6 := by decide
  have h3 : Nat.centralBinom 3 = 20 := by decide
  have h4 : Nat.centralBinom 4 = 70 := by decide
  have h5 : Nat.centralBinom 5 = 252 := by decide
  have h6 : Nat.centralBinom 6 = 924 := by decide
  have h7 : Nat.centralBinom 7 = 3432 := by decide
  have h8 : Nat.centralBinom 8 = 12870 := by decide
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  norm_num

theorem sum_sq_cbc_three : ∑ l ∈ range 3, cbc l ^ 2 = (89 : ℚ) / 64 := by
  simp only [sum_range_succ, range_zero, sum_empty, cbc]
  have h0 : Nat.centralBinom 0 = 1 := by decide
  have h1 : Nat.centralBinom 1 = 2 := by decide
  have h2 : Nat.centralBinom 2 = 6 := by decide
  rw [h0, h1, h2]
  norm_num

/-- The tridisk constant produced by the splitting below:
`(3 + 6)·∑_{l<9} c_l² + 4·∑_{l<3} c_l² = 22951233041 / 2^30 ≈ 21.375`. -/
noncomputable def tridiskConstant : ℝ :=
  9 * ((∑ l ∈ range 9, cbc l ^ 2 : ℚ) : ℝ) + 4 * ((∑ l ∈ range 3, cbc l ^ 2 : ℚ) : ℝ)

theorem tridiskConstant_eq : tridiskConstant = (22951233041 : ℝ) / 1073741824 := by
  unfold tridiskConstant
  rw [sum_sq_cbc_nine, sum_sq_cbc_three]
  push_cast
  norm_num

theorem tridiskConstant_lt : tridiskConstant < 21.38 := by
  rw [tridiskConstant_eq]; norm_num

/-- Hartz's explicit constant `49 √6` (Remark 3.6(a)) exceeds `120`. -/
theorem hartz_constant_gt : (120 : ℝ) < 49 * Real.sqrt 6 := by
  have h : (120 / 49 : ℝ) < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

theorem tridiskConstant_mul_five_lt_hartz : 5 * tridiskConstant < 49 * Real.sqrt 6 := by
  have := hartz_constant_gt
  rw [tridiskConstant_eq]; linarith

/-- Hartz's exponent bookkeeping: `(n + 1)/(⌊n/6⌋ + 1) ≤ 6`, whence `K(⌊n/6⌋, n) ≤ √6`. -/
theorem hartz_ratio_six (n : ℕ) : n + 1 ≤ 6 * (n / 6 + 1) := by omega

end Constants

section Tridisk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A homogeneous polynomial of degree `n` in three variables, coded by the coefficients
`c k₁ k₂` of `z₁^{k₁} z₂^{k₂} z₃^{n-k₁-k₂}` (with `c k₁ k₂ = 0` when `k₁ + k₂ > n`). -/
def triSum (c : ℕ → ℕ → ℂ) (n : ℕ) (w₁ w₂ w₃ : ℂ) : ℂ :=
  ∑ t ∈ range (n + 1) ×ˢ range (n + 1), c t.1 t.2 * w₁ ^ t.1 * w₂ ^ t.2 * w₃ ^ (n - t.1 - t.2)

/-- Operator evaluation `p(T₁, T₂, T₃)`. -/
def triOp (c : ℕ → ℕ → ℂ) (n : ℕ) (T₁ T₂ T₃ : E →L[ℂ] E) : E →L[ℂ] E :=
  ∑ t ∈ range (n + 1) ×ˢ range (n + 1), c t.1 t.2 • (T₁ ^ t.1 * T₂ ^ t.2 * T₃ ^ (n - t.1 - t.2))

/-- **Andô's inequality** for a pair of commuting contractions, as an explicit hypothesis
(Andô 1963; not available in Mathlib): every two-variable polynomial, presented as a finite
sum of monomials, satisfies `‖q(A, B)‖ ≤ sup_{D̄²} |q|`. -/
def AndoPair (A B : E →L[ℂ] E) : Prop :=
  ∀ (s : Finset (ℕ × ℕ)) (e : ℕ × ℕ → ℂ) (α β : ℕ × ℕ → ℕ) (S : ℝ),
    (∀ w₁ w₂ : ℂ, ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 → ‖∑ t ∈ s, e t * w₁ ^ α t * w₂ ^ β t‖ ≤ S) →
      ‖∑ t ∈ s, e t • (A ^ α t * B ^ β t)‖ ≤ S

/-- A coefficient multiplier `μ` with sup-norm bound `L` on one-variable polynomials of
degree `≤ n`. -/
def IsMultiplier (n : ℕ) (μ : ℕ → ℂ) (L : ℝ) : Prop :=
  ∀ (C : ℕ → ℂ) (S : ℝ), (∀ v : ℂ, ‖v‖ ≤ 1 → ‖∑ k ∈ range (n + 1), v ^ k • C k‖ ≤ S) →
    ∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑ k ∈ range (n + 1), (μ k * z ^ k) • C k‖ ≤ L * S

theorem isMultiplier_dlvp {a b : ℕ} (n : ℕ) (hb : 0 < b) (h3 : 3 * a ≤ b) :
    IsMultiplier n (fun k => (dlvpCoeff a b k : ℂ)) 2 := by
  intro C S hS z hz
  have hab : a < b := by omega
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by simp))
  calc _ ≤ ((b : ℝ) + a) / ((b : ℝ) - a) * S := norm_dlvp_multiplier_le hab C hS hz
    _ ≤ 2 * S := mul_le_mul_of_nonneg_right (dlvp_ratio_le_two hb h3) hS0

theorem isMultiplier_one_sub {n : ℕ} {μ : ℕ → ℂ} {L : ℝ} (h : IsMultiplier n μ L) :
    IsMultiplier n (fun k => 1 - μ k) (1 + L) := by
  intro C S hS z hz
  have e : ∑ k ∈ range (n + 1), ((1 - μ k) * z ^ k) • C k
      = ∑ k ∈ range (n + 1), z ^ k • C k - ∑ k ∈ range (n + 1), (μ k * z ^ k) • C k := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl (fun k _ => ?_)
    simp only [smul_eq_mul]; ring
  rw [e]
  calc _ ≤ ‖∑ k ∈ range (n + 1), z ^ k • C k‖ + ‖∑ k ∈ range (n + 1), (μ k * z ^ k) • C k‖ :=
        norm_sub_le _ _
    _ ≤ S + L * S := add_le_add (hS z hz) (h C S hS z hz)
    _ = (1 + L) * S := by ring

theorem triSum_mult_fst {n : ℕ} {μ : ℕ → ℂ} {L : ℝ} (hμ : IsMultiplier n μ L)
    (c : ℕ → ℕ → ℂ) {S : ℝ}
    (hS : ∀ w₁ w₂ w₃ : ℂ, ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 → ‖w₃‖ ≤ 1 → ‖triSum c n w₁ w₂ w₃‖ ≤ S)
    (w₁ w₂ w₃ : ℂ) (h₁ : ‖w₁‖ ≤ 1) (h₂ : ‖w₂‖ ≤ 1) (h₃ : ‖w₃‖ ≤ 1) :
    ‖triSum (fun k₁ k₂ => μ k₁ * c k₁ k₂) n w₁ w₂ w₃‖ ≤ L * S := by
  set C : ℕ → ℂ := fun k₁ =>
    ∑ k₂ ∈ range (n + 1), c k₁ k₂ * w₂ ^ k₂ * w₃ ^ (n - k₁ - k₂)
  have e1 : ∀ v, triSum c n v w₂ w₃ = ∑ k ∈ range (n + 1), v ^ k • C k := by
    intro v
    unfold triSum
    rw [sum_product]
    refine sum_congr rfl (fun k₁ _ => ?_)
    rw [smul_eq_mul, mul_sum]
    refine sum_congr rfl (fun k₂ _ => ?_)
    ring
  have e2 : triSum (fun k₁ k₂ => μ k₁ * c k₁ k₂) n w₁ w₂ w₃
      = ∑ k ∈ range (n + 1), (μ k * w₁ ^ k) • C k := by
    unfold triSum
    rw [sum_product]
    refine sum_congr rfl (fun k₁ _ => ?_)
    rw [smul_eq_mul, mul_sum]
    refine sum_congr rfl (fun k₂ _ => ?_)
    ring
  rw [e2]
  exact hμ C S (fun v hv => by rw [← e1]; exact hS v w₂ w₃ hv h₂ h₃) w₁ h₁

theorem triSum_mult_snd {n : ℕ} {μ : ℕ → ℂ} {L : ℝ} (hμ : IsMultiplier n μ L)
    (c : ℕ → ℕ → ℂ) {S : ℝ}
    (hS : ∀ w₁ w₂ w₃ : ℂ, ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 → ‖w₃‖ ≤ 1 → ‖triSum c n w₁ w₂ w₃‖ ≤ S)
    (w₁ w₂ w₃ : ℂ) (h₁ : ‖w₁‖ ≤ 1) (h₂ : ‖w₂‖ ≤ 1) (h₃ : ‖w₃‖ ≤ 1) :
    ‖triSum (fun k₁ k₂ => μ k₂ * c k₁ k₂) n w₁ w₂ w₃‖ ≤ L * S := by
  set C : ℕ → ℂ := fun k₂ =>
    ∑ k₁ ∈ range (n + 1), c k₁ k₂ * w₁ ^ k₁ * w₃ ^ (n - k₁ - k₂)
  have e1 : ∀ v, triSum c n w₁ v w₃ = ∑ k ∈ range (n + 1), v ^ k • C k := by
    intro v
    unfold triSum
    rw [sum_product_right]
    refine sum_congr rfl (fun k₂ _ => ?_)
    rw [smul_eq_mul, mul_sum]
    refine sum_congr rfl (fun k₁ _ => ?_)
    ring
  have e2 : triSum (fun k₁ k₂ => μ k₂ * c k₁ k₂) n w₁ w₂ w₃
      = ∑ k ∈ range (n + 1), (μ k * w₂ ^ k) • C k := by
    unfold triSum
    rw [sum_product_right]
    refine sum_congr rfl (fun k₂ _ => ?_)
    rw [smul_eq_mul, mul_sum]
    refine sum_congr rfl (fun k₁ _ => ?_)
    ring
  rw [e2]
  exact hμ C S (fun v hv => by rw [← e1]; exact hS w₁ v w₃ h₁ hv h₃) w₂ h₂

variable [CompleteSpace E]

/-- Operator step in the first variable: a piece band-limited in `z₁` to `[m, n]`. -/
theorem norm_triOp_band_fst {T₁ T₂ T₃ : E →L[ℂ] E} (h₁ : ‖T₁‖ ≤ 1)
    (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃) (hAndo : AndoPair T₂ T₃)
    {n m q : ℕ} (c : ℕ → ℕ → ℂ) (hband : ∀ k₁ k₂, c k₁ k₂ ≠ 0 → m ≤ k₁)
    (hq : n + 1 ≤ q * (m + 1)) {S : ℝ}
    (hS : ∀ w₁ w₂ w₃ : ℂ, ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 → ‖w₃‖ ≤ 1 → ‖triSum c n w₁ w₂ w₃‖ ≤ S) :
    ‖triOp c n T₁ T₂ T₃‖ ≤ S * ((∑ l ∈ range q, cbc l ^ 2 : ℚ) : ℝ) := by
  have e : triOp c n T₁ T₂ T₃ = ∑ t ∈ range (n + 1) ×ˢ range (n + 1),
      c t.1 t.2 • ((T₂ ^ t.2 * T₃ ^ (n - t.1 - t.2)) * T₁ ^ t.1) := by
    unfold triOp
    refine sum_congr rfl (fun t _ => ?_)
    rw [← ((h₁₂.pow_pow t.1 t.2).mul_right (h₁₃.pow_pow t.1 (n - t.1 - t.2))).eq, mul_assoc]
  rw [e]
  refine norm_sum_le_of_band h₁ (range (n + 1) ×ˢ range (n + 1)) (fun t => c t.1 t.2)
    (fun t => T₂ ^ t.2 * T₃ ^ (n - t.1 - t.2)) (fun t _ =>
    (h₁₂.pow_right _).mul_right (h₁₃.pow_right _)) (fun t => t.1) (fun t ht hne => ?_) hq
    (fun z hz => ?_)
  · exact ⟨hband _ _ hne, by have := (mem_product.1 ht).1; rw [mem_range] at this; omega⟩
  · apply hAndo _ _ (fun t => t.2) (fun t => n - t.1 - t.2)
    intro w₂ w₃ hw₂ hw₃
    have := hS z w₂ w₃ hz.le hw₂ hw₃
    convert this using 2
    unfold triSum
    refine sum_congr rfl (fun t _ => ?_)
    ring

/-- Operator step in the second variable. -/
theorem norm_triOp_band_snd {T₁ T₂ T₃ : E →L[ℂ] E} (h₂ : ‖T₂‖ ≤ 1)
    (h₁₂ : Commute T₁ T₂) (h₂₃ : Commute T₂ T₃) (hAndo : AndoPair T₁ T₃)
    {n m q : ℕ} (c : ℕ → ℕ → ℂ) (hband : ∀ k₁ k₂, c k₁ k₂ ≠ 0 → m ≤ k₂)
    (hq : n + 1 ≤ q * (m + 1)) {S : ℝ}
    (hS : ∀ w₁ w₂ w₃ : ℂ, ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 → ‖w₃‖ ≤ 1 → ‖triSum c n w₁ w₂ w₃‖ ≤ S) :
    ‖triOp c n T₁ T₂ T₃‖ ≤ S * ((∑ l ∈ range q, cbc l ^ 2 : ℚ) : ℝ) := by
  have e : triOp c n T₁ T₂ T₃ = ∑ t ∈ range (n + 1) ×ˢ range (n + 1),
      c t.1 t.2 • ((T₁ ^ t.1 * T₃ ^ (n - t.1 - t.2)) * T₂ ^ t.2) := by
    unfold triOp
    refine sum_congr rfl (fun t _ => ?_)
    rw [mul_assoc, mul_assoc, (h₂₃.pow_pow t.2 (n - t.1 - t.2)).eq]
  rw [e]
  refine norm_sum_le_of_band h₂ (range (n + 1) ×ˢ range (n + 1)) (fun t => c t.1 t.2)
    (fun t => T₁ ^ t.1 * T₃ ^ (n - t.1 - t.2)) (fun t _ =>
    (h₁₂.symm.pow_right _).mul_right (h₂₃.pow_right _)) (fun t => t.2) (fun t ht hne => ?_) hq
    (fun z hz => ?_)
  · exact ⟨hband _ _ hne, by have := (mem_product.1 ht).2; rw [mem_range] at this; omega⟩
  · apply hAndo _ _ (fun t => t.1) (fun t => n - t.1 - t.2)
    intro w₁ w₃ hw₁ hw₃
    have := hS w₁ z w₃ hw₁ hz.le hw₃
    convert this using 2
    unfold triSum
    refine sum_congr rfl (fun t _ => ?_)
    ring

/-- Operator step in the third variable. -/
theorem norm_triOp_band_thd {T₁ T₂ T₃ : E →L[ℂ] E} (h₃ : ‖T₃‖ ≤ 1)
    (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃) (hAndo : AndoPair T₁ T₂)
    {n m q : ℕ} (c : ℕ → ℕ → ℂ) (hband : ∀ k₁ k₂, c k₁ k₂ ≠ 0 → m ≤ n - k₁ - k₂)
    (hq : n + 1 ≤ q * (m + 1)) {S : ℝ}
    (hS : ∀ w₁ w₂ w₃ : ℂ, ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 → ‖w₃‖ ≤ 1 → ‖triSum c n w₁ w₂ w₃‖ ≤ S) :
    ‖triOp c n T₁ T₂ T₃‖ ≤ S * ((∑ l ∈ range q, cbc l ^ 2 : ℚ) : ℝ) := by
  refine norm_sum_le_of_band h₃ (range (n + 1) ×ˢ range (n + 1)) (fun t => c t.1 t.2)
    (fun t => T₁ ^ t.1 * T₂ ^ t.2) (fun t _ =>
    (h₁₃.symm.pow_right _).mul_right (h₂₃.symm.pow_right _)) (fun t => n - t.1 - t.2)
    (fun t _ hne => ⟨hband _ _ hne, by omega⟩) hq (fun z hz => ?_)
  apply hAndo _ _ (fun t => t.1) (fun t => t.2)
  intro w₁ w₂ hw₁ hw₂
  have := hS w₁ w₂ z hw₁ hw₂ hz.le
  convert this using 2
  unfold triSum
  refine sum_congr rfl (fun t _ => ?_)
  ring

/-- **Homogeneous von Neumann inequality on the tridisk with an explicit constant.**
Let `T₁, T₂, T₃` be commuting contractions on a Hilbert space such that each pair satisfies
Andô's inequality (`AndoPair`; this is Andô's theorem, taken here as an explicit hypothesis).
Then for every homogeneous polynomial `p` of degree `n ≥ 1` in three variables,
`‖p(T)‖ ≤ tridiskConstant · sup_{D̄³} |p|`, where `tridiskConstant ≈ 21.375`.

Proof: with `b = ⌊(n-1)/3⌋ + 1`, `a = ⌊b/3⌋` and the de la Vallée-Poussin multiplier
`φ = dlvpCoeff a b` (norm `≤ 2`), split `p = (1-φ₁)p + φ₁(1-φ₂)p + φ₁φ₂p`
(sup-norms `≤ 3, 6, 4`), which are band-limited in `z₁`, `z₂`, `z₃` to `[a+1,n]`, `[a+1,n]`,
`[b,n]`; apply the operator-coefficient inequality with Hartz's `g²` factorization. -/
theorem norm_triOp_le_of_ando {T₁ T₂ T₃ : E →L[ℂ] E} (h₁ : ‖T₁‖ ≤ 1) (h₂ : ‖T₂‖ ≤ 1)
    (h₃ : ‖T₃‖ ≤ 1) (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃)
    (hA₁₂ : AndoPair T₁ T₂) (hA₁₃ : AndoPair T₁ T₃) (hA₂₃ : AndoPair T₂ T₃)
    {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℕ → ℂ) (hc : ∀ k₁ k₂, n < k₁ + k₂ → c k₁ k₂ = 0) {S : ℝ}
    (hS : ∀ w₁ w₂ w₃ : ℂ, ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 → ‖w₃‖ ≤ 1 → ‖triSum c n w₁ w₂ w₃‖ ≤ S) :
    ‖triOp c n T₁ T₂ T₃‖ ≤ tridiskConstant * S := by
  set b := (n - 1) / 3 + 1 with hb
  set a := b / 3 with ha
  have hb0 : 0 < b := by omega
  have h3 : 3 * a ≤ b := by omega
  set φ : ℕ → ℂ := fun k => (dlvpCoeff a b k : ℂ) with hφ
  have hφM : IsMultiplier n φ 2 := isMultiplier_dlvp n hb0 h3
  have hψM : IsMultiplier n (fun k => 1 - φ k) (1 + 2) := isMultiplier_one_sub hφM
  have hφ1 : ∀ k, k ≤ a → 1 - φ k = 0 := by
    intro k hk; simp [hφ, dlvpCoeff_eq_one (by omega : a < b) hk]
  have hφ0 : ∀ k, b ≤ k → φ k = 0 := by
    intro k hk; simp [hφ, dlvpCoeff_eq_zero hk (by omega : a < b)]
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 0 0 (by simp) (by simp) (by simp))
  -- the three pieces
  set c₁ : ℕ → ℕ → ℂ := fun k₁ k₂ => (1 - φ k₁) * c k₁ k₂ with hc₁
  set d : ℕ → ℕ → ℂ := fun k₁ k₂ => (1 - φ k₂) * c k₁ k₂ with hd
  set c₂ : ℕ → ℕ → ℂ := fun k₁ k₂ => φ k₁ * d k₁ k₂ with hc₂
  set d' : ℕ → ℕ → ℂ := fun k₁ k₂ => φ k₂ * c k₁ k₂ with hd'
  set c₃ : ℕ → ℕ → ℂ := fun k₁ k₂ => φ k₁ * d' k₁ k₂ with hc₃
  have hsplit : triOp c n T₁ T₂ T₃
      = triOp c₁ n T₁ T₂ T₃ + triOp c₂ n T₁ T₂ T₃ + triOp c₃ n T₁ T₂ T₃ := by
    unfold triOp
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl (fun t _ => ?_)
    rw [← add_smul, ← add_smul]
    congr 1
    simp only [hc₁, hc₂, hc₃, hd, hd']
    ring
  -- sup-norm bounds of the pieces
  have hS₁ := triSum_mult_fst hψM c hS
  have hSd := triSum_mult_snd hψM c hS
  have hS₂ := triSum_mult_fst hφM d hSd
  have hSd' := triSum_mult_snd hφM c hS
  have hS₃ := triSum_mult_fst hφM d' hSd'
  -- band conditions
  have hb₁ : ∀ k₁ k₂, c₁ k₁ k₂ ≠ 0 → a + 1 ≤ k₁ := by
    intro k₁ k₂ h
    by_contra hk
    exact h (by simp only [hc₁]; rw [hφ1 k₁ (by omega), zero_mul])
  have hb₂ : ∀ k₁ k₂, c₂ k₁ k₂ ≠ 0 → a + 1 ≤ k₂ := by
    intro k₁ k₂ h
    by_contra hk
    exact h (by simp only [hc₂, hd]; rw [hφ1 k₂ (by omega), zero_mul, mul_zero])
  have hb₃ : ∀ k₁ k₂, c₃ k₁ k₂ ≠ 0 → b ≤ n - k₁ - k₂ := by
    intro k₁ k₂ h
    have hk₁ : k₁ < b := by
      by_contra hk; exact h (by simp only [hc₃]; rw [hφ0 k₁ (by omega), zero_mul])
    have hk₂ : k₂ < b := by
      by_contra hk; exact h (by simp only [hc₃, hd']; rw [hφ0 k₂ (by omega), zero_mul, mul_zero])
    have hk : k₁ + k₂ ≤ n := by
      by_contra hk
      exact h (by simp only [hc₃, hd']; rw [hc k₁ k₂ (by omega), mul_zero, mul_zero])
    omega
  have n₁ := norm_triOp_band_fst h₁ h₁₂ h₁₃ hA₂₃ c₁ hb₁ (q := 9) (by omega) hS₁
  have n₂ := norm_triOp_band_snd h₂ h₁₂ h₂₃ hA₁₃ c₂ hb₂ (q := 9) (by omega) hS₂
  have n₃ := norm_triOp_band_thd h₃ h₁₃ h₂₃ hA₁₂ c₃ hb₃ (q := 3) (by omega) hS₃
  rw [hsplit]
  unfold tridiskConstant
  calc ‖triOp c₁ n T₁ T₂ T₃ + triOp c₂ n T₁ T₂ T₃ + triOp c₃ n T₁ T₂ T₃‖
      ≤ ‖triOp c₁ n T₁ T₂ T₃‖ + ‖triOp c₂ n T₁ T₂ T₃‖ + ‖triOp c₃ n T₁ T₂ T₃‖ :=
        norm_add₃_le
    _ ≤ (1 + 2) * S * ((∑ l ∈ range 9, cbc l ^ 2 : ℚ) : ℝ)
        + 2 * ((1 + 2) * S) * ((∑ l ∈ range 9, cbc l ^ 2 : ℚ) : ℝ)
        + 2 * (2 * S) * ((∑ l ∈ range 3, cbc l ^ 2 : ℚ) : ℝ) := add_le_add (add_le_add n₁ n₂) n₃
    _ = _ := by ring

end Tridisk

end OperatorTheoryNotes.TridiskHomogeneousVonNeumann
