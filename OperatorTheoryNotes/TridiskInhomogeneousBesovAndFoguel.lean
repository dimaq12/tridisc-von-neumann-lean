import Mathlib
import OperatorTheoryNotes.TridiskHomogeneousVonNeumann

/-!
# Inhomogeneous von Neumann bounds on the tridisk and Foguel–Hankel triples

Reference: M. Hartz, *Von Neumann's inequality on the polydisc*, Math. Ann. 391 (2025), no. 4, 5235–5264 (arXiv:2311.14548;
result numbers as in arXiv v2).

Polynomials in three variables are coded by coefficients `c : ℕ × ℕ × ℕ → ℂ` on the box
`{0,…,B}³`; no homogeneity is assumed. Andô's inequality enters only through the explicit
hypothesis `AndoPair` of `TridiskHomogeneousVonNeumann`.

* `norm_polyOp_le_of_band`: explicit form of Hartz, Theorem 3.4 for `d = 3`: if `p` is
  `(m,n)`-band-limited in total degree (`m ≥ 1`), then with `b = ⌊(m-1)/3⌋ + 1`,
  `a = ⌊b/3⌋`, the de la Vallée-Poussin splitting `p = (1-φ₁)p + φ₁(1-φ₂)p + φ₁φ₂p`
  still works (`k₃ ≥ m - 2(b-1) ≥ b` on the third piece), giving
  `‖p(T)‖ ≤ (9 K_{q₁} + 4 K_{q₃}) ‖p‖_∞` whenever `n+1 ≤ q₁(a+2)` and `n+1 ≤ q₃(b+1)`.
* `norm_polyOp_le_of_dyadic_band`: on packets with `n ≤ 4m`, `‖p(T)‖ ≤ bandConstant ‖p‖_∞`
  with `bandConstant = 9 K_36 + 4 K_12 < 27.5` (`bandConstant_lt`).
* `norm_polyOp_le_log`: explicit form of Hartz, Proposition 3.1 for `d = 3`:
  `‖p(T)‖ ≤ (∑_{l ≤ B} c_l²) ‖p‖_∞ ≤ (4/3 + (log B)/3) ‖p‖_∞` where `B` bounds the degree in
  `z₃` (`sum_sq_cbc_le_log`). Only one Andô pair is used.
* `norm_polyOp_le_besov`: discrete radial Besov bound (explicit form of the proof of Hartz,
  Corollary 3.7 for `d = 3`): `‖p(T)‖ ≤ |p(0)| + bandConstant · ∑_{s ≤ L} ‖p ⋆ W_s‖_∞`,
  with radial dyadic de la Vallée-Poussin packets `W_s`; `norm_polyOp_le_clog` gives
  `‖p(T)‖ ≤ (1 + 6 · bandConstant · (⌈log₂ N⌉ + 1)) ‖p‖_∞`.
* `isBlockContraction_iff` (Hartz, Lemma 3.8): for an isometry `V`, a co-isometry `W` and
  `0 ≤ r < 1`, the operator `[[rV, 0], [H, rW]]` on `E ⊕₂ F` is a contraction iff
  `r² + ‖H‖ ≤ 1`.
* `polyOp_blk`: for lower-triangular blocks `T_j = [[A_j, 0], [H_j, C_j]]` with
  `H_i A_j = C_j H_i`, `p(T) = [[p(A), 0], [∑_j H_j (∂_j p)(A), p(C)]]`.
* `norm_derivative_eval_le`: discrete Cauchy estimate `|P'(z)| ≤ ‖P‖_∞/(1-|z|)`.
* `foguel_hankel_polyOp_bound` / `foguel_hankel_polyOp_bound_of_contraction` (Hartz,
  Proposition 3.10 for `d = 3`): three Foguel–Hankel blocks satisfy
  `‖p(T)‖ ≤ √38 ‖p‖_∞` for all polynomials of all degrees. The `1 - r²` of Lemma 3.8 cancels
  the `1/(1-r)` of the Cauchy estimate. Hartz obtains the constant `d + 1 = 4` using the
  Schwarz–Pick lemma (not used here). Von Neumann's inequality for the isometric and
  co-isometric triples (Itô's theorem in Hartz) is the explicit hypothesis
  `VonNeumannTriple`. Hartz's Proposition 3.9 (constant `1`, via Nehari and Drury) is not
  formalized.

Here `c_l = 4^{-l} C(2l,l)` and `K_q = ∑_{l<q} c_l²`. The constants are explicit versions of
Hartz's `≲` statements; the question whether von Neumann's inequality holds up to a constant
for commuting contraction triples remains open.
-/

open Finset ComplexConjugate

namespace OperatorTheoryNotes.TridiskInhomogeneousBesovAndFoguel

open OperatorTheoryNotes.TridiskHomogeneousVonNeumann

section Constants

/-- Recursion `c_{l+1} = c_l (2l+1)/(2l+2)`. -/
theorem cbc_succ (l : ℕ) : cbc (l + 1) = cbc l * (2 * l + 1) / (2 * l + 2) := by
  have h := Nat.succ_mul_centralBinom_succ l
  have h' : ((l : ℚ) + 1) * (Nat.centralBinom (l + 1) : ℚ)
      = 2 * (2 * l + 1) * (Nat.centralBinom l : ℚ) := by exact_mod_cast h
  unfold cbc
  have hl : ((l : ℚ) + 1) ≠ 0 := by positivity
  have hc : (Nat.centralBinom (l + 1) : ℚ) = 2 * (2 * l + 1) * Nat.centralBinom l / (l + 1) := by
    rw [eq_div_iff hl, ← h']; ring
  rw [hc, pow_succ]
  field_simp
  ring

/-- `c_l² ≤ 1/(3l+1)`. -/
theorem cbc_sq_le (l : ℕ) : cbc l ^ 2 ≤ 1 / (3 * (l : ℚ) + 1) := by
  induction l with
  | zero => simp [cbc]
  | succ l ih =>
    rw [cbc_succ, div_pow, mul_pow]
    have hl : (0 : ℚ) ≤ l := by positivity
    have h1 : (0 : ℚ) < 2 * l + 2 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by push_cast; positivity)]
    have h2 : cbc l ^ 2 * (3 * l + 1) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at ih
    have h3 : (0 : ℚ) ≤ cbc l ^ 2 := by positivity
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℚ) ≤ (2 * l + 1) ^ 2 *
      (3 * l + 4)), sq_nonneg (l : ℚ)]

theorem sum_sq_cbc_le_tail {p q : ℕ} (hpq : p ≤ q) :
    ∑ l ∈ range q, cbc l ^ 2 ≤ ∑ l ∈ range p, cbc l ^ 2 + ∑ l ∈ Ico p q, 1 / (3 * (l : ℚ) + 1) := by
  rw [← sum_range_add_sum_Ico _ hpq]
  gcongr with l
  exact cbc_sq_le l

/-- The packet constant `9 K_36 + 4 K_12`. -/
noncomputable def bandConstant : ℝ :=
  9 * ((∑ l ∈ range 36, cbc l ^ 2 : ℚ) : ℝ) + 4 * ((∑ l ∈ range 12, cbc l ^ 2 : ℚ) : ℝ)

theorem bandConstant_lt : bandConstant < 27.5 := by
  have h36 := sum_sq_cbc_le_tail (p := 9) (q := 36) (by norm_num)
  have h12 := sum_sq_cbc_le_tail (p := 9) (q := 12) (by norm_num)
  rw [sum_sq_cbc_nine] at h36 h12
  have e36 : ∑ l ∈ Ico (9 : ℕ) 36, 1 / (3 * (l : ℚ) + 1)
      = ∑ l ∈ range 27, 1 / (3 * ((l + 9 : ℕ) : ℚ) + 1) := by
    rw [sum_Ico_eq_sum_range]; refine sum_congr rfl (fun l _ => ?_); push_cast; ring_nf
  have e12 : ∑ l ∈ Ico (9 : ℕ) 12, 1 / (3 * (l : ℚ) + 1)
      = ∑ l ∈ range 3, 1 / (3 * ((l + 9 : ℕ) : ℚ) + 1) := by
    rw [sum_Ico_eq_sum_range]; refine sum_congr rfl (fun l _ => ?_); push_cast; ring_nf
  have t36 : ∑ l ∈ Ico (9 : ℕ) 36, 1 / (3 * (l : ℚ) + 1) ≤ 467 / 1000 := by
    rw [e36]; simp only [sum_range_succ, range_zero, sum_empty]; norm_num
  have t12 : ∑ l ∈ Ico (9 : ℕ) 12, 1 / (3 * (l : ℚ) + 1) ≤ 98 / 1000 := by
    rw [e12]; simp only [sum_range_succ, range_zero, sum_empty]; norm_num
  have hq : 9 * (∑ l ∈ range 36, cbc l ^ 2) + 4 * (∑ l ∈ range 12, cbc l ^ 2) < (27.5 : ℚ) := by
    linarith
  have hq' : ((9 * (∑ l ∈ range 36, cbc l ^ 2) + 4 * (∑ l ∈ range 12, cbc l ^ 2) : ℚ) : ℝ)
      < ((55 / 2 : ℚ) : ℝ) := by
    rw [Rat.cast_lt]; linarith
  unfold bandConstant
  push_cast at hq' ⊢
  norm_num
  linarith

theorem bandConstant_nonneg : 0 ≤ bandConstant := by
  unfold bandConstant
  have h1 : (0 : ℚ) ≤ ∑ l ∈ range 36, cbc l ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have h2 : (0 : ℚ) ≤ ∑ l ∈ range 12, cbc l ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have h1' : (0 : ℝ) ≤ ((∑ l ∈ range 36, cbc l ^ 2 : ℚ) : ℝ) := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ ((∑ l ∈ range 12, cbc l ^ 2 : ℚ) : ℝ) := by exact_mod_cast h2
  positivity

/-- Logarithmic growth of Hartz's constant: `∑_{l ≤ N} c_l² ≤ 4/3 + (log N)/3`. -/
theorem sum_sq_cbc_le_log (N : ℕ) :
    ((∑ l ∈ range (N + 1), cbc l ^ 2 : ℚ) : ℝ) ≤ 4 / 3 + Real.log N / 3 := by
  have h1 : ∑ l ∈ range (N + 1), cbc l ^ 2 ≤ 1 + harmonic N / 3 := by
    rw [sum_range_succ', harmonic, sum_div]
    have h0 : cbc 0 ^ 2 = 1 := by simp [cbc]
    rw [h0, add_comm]
    gcongr with i
    refine (cbc_sq_le (i + 1)).trans ?_
    have hx : (0 : ℚ) < ((i + 1 : ℕ) : ℚ) := by positivity
    calc 1 / (3 * ((i + 1 : ℕ) : ℚ) + 1) ≤ 1 / (3 * ((i + 1 : ℕ) : ℚ)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = _ := by ring
  have h2 := harmonic_le_one_add_log N
  have h1' : ((∑ l ∈ range (N + 1), cbc l ^ 2 : ℚ) : ℝ) ≤ 1 + (harmonic N : ℝ) / 3 := by
    exact_mod_cast h1
  linarith

end Constants

section Multipliers

theorem isMultiplier_sub {n : ℕ} {μ ν : ℕ → ℂ} {L₁ L₂ : ℝ} (hμ : IsMultiplier n μ L₁)
    (hν : IsMultiplier n ν L₂) : IsMultiplier n (fun k => μ k - ν k) (L₁ + L₂) := by
  intro C S hS z hz
  have e : ∑ k ∈ range (n + 1), ((μ k - ν k) * z ^ k) • C k
      = ∑ k ∈ range (n + 1), (μ k * z ^ k) • C k - ∑ k ∈ range (n + 1), (ν k * z ^ k) • C k := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl (fun k _ => ?_)
    rw [← sub_smul]; congr 1; ring
  rw [e, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hμ C S hS z hz) (hν C S hS z hz))

/-- Extracting the constant coefficient has multiplier norm `1`. -/
theorem isMultiplier_delta (n : ℕ) :
    IsMultiplier n (fun k => if k = 0 then 1 else 0) 1 := by
  intro C S hS z _
  have e : ∀ w : ℂ, ∑ k ∈ range (n + 1), ((if k = 0 then (1 : ℂ) else 0) * w ^ k) • C k = C 0 := by
    intro w
    rw [sum_eq_single 0 (fun k _ hk => by simp [hk]) (fun h => by simp at h)]
    simp
  have h0 := hS 0 (by simp)
  have e0 : ∑ k ∈ range (n + 1), (0 : ℂ) ^ k • C k = C 0 := by
    rw [sum_eq_single 0 (fun k _ hk => by simp [hk]) (fun h => by simp at h)]
    simp
  rw [e, one_mul]; rw [e0] at h0; exact h0

/-- The doubling de la Vallée-Poussin multiplier `V_M` (`1` on `[0,M]`, `0` on `[2M,∞)`). -/
theorem isMultiplier_dlvp_double (n : ℕ) {M : ℕ} (hM : 0 < M) :
    IsMultiplier n (fun k => (dlvpCoeff M (2 * M) k : ℂ)) 3 := by
  intro C S hS z hz
  have h := norm_dlvp_multiplier_le (n := n) (show M < 2 * M by omega) C hS hz
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e : (((2 * M : ℕ) : ℝ) + M) / (((2 * M : ℕ) : ℝ) - M) = 3 := by
    push_cast; field_simp; ring
  rwa [e] at h

/-- General transfer of a one-variable multiplier along an exponent map `κ`. -/
theorem norm_sum_mult_le {ι : Type*} (s : Finset ι) (κ : ι → ℕ) {n : ℕ}
    (hκ : ∀ t ∈ s, κ t ≤ n) {μ : ℕ → ℂ} {L : ℝ} (hμ : IsMultiplier n μ L) (f : ι → ℂ) {S : ℝ}
    (hS : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖∑ t ∈ s, v ^ κ t * f t‖ ≤ S) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖∑ t ∈ s, μ (κ t) * z ^ κ t * f t‖ ≤ L * S := by
  classical
  set C : ℕ → ℂ := fun k => ∑ t ∈ s.filter (fun t => κ t = k), f t with hC
  have key : ∀ g : ℕ → ℂ, ∑ t ∈ s, g (κ t) * f t = ∑ k ∈ range (n + 1), g k • C k := by
    intro g
    rw [← sum_fiberwise_of_maps_to (t := range (n + 1)) (g := κ)
      (fun t ht => mem_range.2 (Nat.lt_succ_of_le (hκ t ht)))]
    refine sum_congr rfl (fun k _ => ?_)
    rw [hC, smul_eq_mul, mul_sum]
    refine sum_congr rfl (fun t ht => ?_)
    rw [(mem_filter.1 ht).2]
  have h1 := key (fun k => μ k * z ^ k)
  rw [h1]
  exact hμ C S (fun v hv => by
    have := key (fun k => v ^ k)
    rw [← this]; exact hS v hv) z hz

end Multipliers

section Poly

/-- The coefficient box `{0,…,B}³`. -/
abbrev box (B : ℕ) : Finset (ℕ × ℕ × ℕ) := range (B + 1) ×ˢ range (B + 1) ×ˢ range (B + 1)

/-- Total degree of a multi-index. -/
def deg (t : ℕ × ℕ × ℕ) : ℕ := t.1 + t.2.1 + t.2.2

/-- Evaluation of the polynomial `∑_{t ∈ box B} c_t z^t`. -/
def polyEval (B : ℕ) (c : ℕ × ℕ × ℕ → ℂ) (w₁ w₂ w₃ : ℂ) : ℂ :=
  ∑ t ∈ box B, c t * w₁ ^ t.1 * w₂ ^ t.2.1 * w₃ ^ t.2.2

/-- `S` bounds the polynomial with coefficients `c` on the closed tridisk. -/
def SupBound (B : ℕ) (c : ℕ × ℕ × ℕ → ℂ) (S : ℝ) : Prop :=
  ∀ w₁ w₂ w₃ : ℂ, ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 → ‖w₃‖ ≤ 1 → ‖polyEval B c w₁ w₂ w₃‖ ≤ S

theorem SupBound.nonneg {B : ℕ} {c : ℕ × ℕ × ℕ → ℂ} {S : ℝ} (h : SupBound B c S) : 0 ≤ S :=
  (norm_nonneg _).trans (h 0 0 0 (by simp) (by simp) (by simp))

theorem polyEval_zero (B : ℕ) (c : ℕ × ℕ × ℕ → ℂ) : polyEval B c 0 0 0 = c (0, 0, 0) := by
  unfold polyEval
  rw [sum_eq_single (0, 0, 0)]
  · simp
  · intro t _ ht
    rcases t with ⟨a, b, d⟩
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · have hd : d ≠ 0 := by rintro rfl; exact ht (by rw [ha, hb])
        simp [hd]
      · simp [hb]
    · simp [ha]
  · intro h; simp at h

theorem supBound_mult_fst {B : ℕ} {μ : ℕ → ℂ} {L : ℝ} (hμ : IsMultiplier B μ L)
    {c : ℕ × ℕ × ℕ → ℂ} {S : ℝ} (hS : SupBound B c S) :
    SupBound B (fun t => μ t.1 * c t) (L * S) := by
  intro w₁ w₂ w₃ h₁ h₂ h₃
  have h := norm_sum_mult_le (box B) (fun t => t.1)
    (fun t ht => Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 ht).1)) hμ
    (fun t => c t * w₂ ^ t.2.1 * w₃ ^ t.2.2) (S := S) (fun v hv => by
      have := hS v w₂ w₃ hv h₂ h₃
      unfold polyEval at this
      convert this using 2
      refine sum_congr rfl (fun t _ => ?_); ring) w₁ h₁
  unfold polyEval
  convert h using 2
  refine sum_congr rfl (fun t _ => ?_); ring

theorem supBound_mult_snd {B : ℕ} {μ : ℕ → ℂ} {L : ℝ} (hμ : IsMultiplier B μ L)
    {c : ℕ × ℕ × ℕ → ℂ} {S : ℝ} (hS : SupBound B c S) :
    SupBound B (fun t => μ t.2.1 * c t) (L * S) := by
  intro w₁ w₂ w₃ h₁ h₂ h₃
  have h := norm_sum_mult_le (box B) (fun t => t.2.1)
    (fun t ht => Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 (mem_product.1 ht).2).1)) hμ
    (fun t => c t * w₁ ^ t.1 * w₃ ^ t.2.2) (S := S) (fun v hv => by
      have := hS w₁ v w₃ h₁ hv h₃
      unfold polyEval at this
      convert this using 2
      refine sum_congr rfl (fun t _ => ?_); ring) w₂ h₂
  unfold polyEval
  convert h using 2
  refine sum_congr rfl (fun t _ => ?_); ring

theorem deg_le_of_mem_box {B : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ box B) : deg t ≤ 3 * B := by
  simp only [mem_product, mem_range] at ht
  unfold deg; omega

/-- Radial multipliers (acting on the total degree) transfer from one variable. -/
theorem supBound_mult_rad {B : ℕ} {μ : ℕ → ℂ} {L : ℝ} (hμ : IsMultiplier (3 * B) μ L)
    {c : ℕ × ℕ × ℕ → ℂ} {S : ℝ} (hS : SupBound B c S) :
    SupBound B (fun t => μ (deg t) * c t) (L * S) := by
  intro w₁ w₂ w₃ h₁ h₂ h₃
  have h := norm_sum_mult_le (box B) deg (fun t ht => deg_le_of_mem_box ht) hμ
    (fun t => c t * w₁ ^ t.1 * w₂ ^ t.2.1 * w₃ ^ t.2.2) (S := S) (fun v hv => by
      have := hS (v * w₁) (v * w₂) (v * w₃)
        (by rw [norm_mul]; nlinarith [norm_nonneg v, norm_nonneg w₁])
        (by rw [norm_mul]; nlinarith [norm_nonneg v, norm_nonneg w₂])
        (by rw [norm_mul]; nlinarith [norm_nonneg v, norm_nonneg w₃])
      unfold polyEval at this
      convert this using 2
      refine sum_congr rfl (fun t _ => ?_); unfold deg; ring) 1 (by simp)
  unfold polyEval
  convert h using 2
  refine sum_congr rfl (fun t _ => ?_); simp only [one_pow, mul_one]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Operator evaluation `p(T₁, T₂, T₃) = ∑_{t ∈ box B} c_t T₁^{t₁} T₂^{t₂} T₃^{t₃}`. -/
def polyOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (B : ℕ) (c : ℕ × ℕ × ℕ → ℂ)
    (T₁ T₂ T₃ : X →L[ℂ] X) : X →L[ℂ] X :=
  ∑ t ∈ box B, c t • (T₁ ^ t.1 * T₂ ^ t.2.1 * T₃ ^ t.2.2)

/-- `AndoPair` for sums indexed by an arbitrary finite set (regrouping by exponents). -/
theorem ando_apply_sum {A B : E →L[ℂ] E} (hA : AndoPair A B) {ι : Type*} (s : Finset ι)
    (e : ι → ℂ) (α β : ι → ℕ) {S : ℝ}
    (hS : ∀ w₁ w₂ : ℂ, ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 → ‖∑ t ∈ s, e t * w₁ ^ α t * w₂ ^ β t‖ ≤ S) :
    ‖∑ t ∈ s, e t • (A ^ α t * B ^ β t)‖ ≤ S := by
  classical
  set g : ι → ℕ × ℕ := fun t => (α t, β t) with hg
  set e' : ℕ × ℕ → ℂ := fun p => ∑ t ∈ s.filter (fun t => g t = p), e t with he'
  have hmaps : ∀ t ∈ s, g t ∈ s.image g := fun t ht => mem_image_of_mem g ht
  have h1 : ∑ t ∈ s, e t • (A ^ α t * B ^ β t)
      = ∑ p ∈ s.image g, e' p • (A ^ p.1 * B ^ p.2) := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl (fun p _ => ?_)
    rw [he', sum_smul]
    refine sum_congr rfl (fun t ht => ?_)
    rw [← (mem_filter.1 ht).2]
  rw [h1]
  apply hA (s.image g) e' Prod.fst Prod.snd S
  intro w₁ w₂ hw₁ hw₂
  have h2 : ∑ t ∈ s, e t * w₁ ^ α t * w₂ ^ β t
      = ∑ p ∈ s.image g, e' p * w₁ ^ p.1 * w₂ ^ p.2 := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl (fun p _ => ?_)
    rw [he', sum_mul, sum_mul]
    refine sum_congr rfl (fun t ht => ?_)
    rw [← (mem_filter.1 ht).2]
  rw [← h2]
  exact hS w₁ w₂ hw₁ hw₂

variable [CompleteSpace E]

/-- Operator step in `z₁`: pieces band-limited in the exponent of `z₁`. -/
theorem norm_polyOp_band_fst {T₁ T₂ T₃ : E →L[ℂ] E} (h₁ : ‖T₁‖ ≤ 1)
    (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃) (hA : AndoPair T₂ T₃)
    {B m n q : ℕ} (c : ℕ × ℕ × ℕ → ℂ) (hband : ∀ t ∈ box B, c t ≠ 0 → m ≤ t.1 ∧ t.1 ≤ n)
    (hq : n + 1 ≤ q * (m + 1)) {S : ℝ} (hS : SupBound B c S) :
    ‖polyOp B c T₁ T₂ T₃‖ ≤ S * ((∑ l ∈ range q, cbc l ^ 2 : ℚ) : ℝ) := by
  have e : polyOp B c T₁ T₂ T₃ = ∑ t ∈ box B, c t • ((T₂ ^ t.2.1 * T₃ ^ t.2.2) * T₁ ^ t.1) := by
    unfold polyOp
    refine sum_congr rfl (fun t _ => ?_)
    rw [← ((h₁₂.pow_pow t.1 t.2.1).mul_right (h₁₃.pow_pow t.1 t.2.2)).eq, mul_assoc]
  rw [e]
  refine norm_sum_le_of_band h₁ (box B) c (fun t => T₂ ^ t.2.1 * T₃ ^ t.2.2)
    (fun t _ => (h₁₂.pow_right _).mul_right (h₁₃.pow_right _)) (fun t => t.1) hband hq
    (fun z hz => ?_)
  refine ando_apply_sum hA (box B) (fun t => c t * z ^ t.1) (fun t => t.2.1) (fun t => t.2.2)
    (fun w₂ w₃ hw₂ hw₃ => ?_)
  have := hS z w₂ w₃ hz.le hw₂ hw₃
  unfold polyEval at this
  convert this using 2

/-- Operator step in `z₂`. -/
theorem norm_polyOp_band_snd {T₁ T₂ T₃ : E →L[ℂ] E} (h₂ : ‖T₂‖ ≤ 1)
    (h₁₂ : Commute T₁ T₂) (h₂₃ : Commute T₂ T₃) (hA : AndoPair T₁ T₃)
    {B m n q : ℕ} (c : ℕ × ℕ × ℕ → ℂ) (hband : ∀ t ∈ box B, c t ≠ 0 → m ≤ t.2.1 ∧ t.2.1 ≤ n)
    (hq : n + 1 ≤ q * (m + 1)) {S : ℝ} (hS : SupBound B c S) :
    ‖polyOp B c T₁ T₂ T₃‖ ≤ S * ((∑ l ∈ range q, cbc l ^ 2 : ℚ) : ℝ) := by
  have e : polyOp B c T₁ T₂ T₃ = ∑ t ∈ box B, c t • ((T₁ ^ t.1 * T₃ ^ t.2.2) * T₂ ^ t.2.1) := by
    unfold polyOp
    refine sum_congr rfl (fun t _ => ?_)
    rw [mul_assoc, mul_assoc, (h₂₃.pow_pow t.2.1 t.2.2).eq]
  rw [e]
  refine norm_sum_le_of_band h₂ (box B) c (fun t => T₁ ^ t.1 * T₃ ^ t.2.2)
    (fun t _ => (h₁₂.symm.pow_right _).mul_right (h₂₃.pow_right _)) (fun t => t.2.1) hband hq
    (fun z hz => ?_)
  refine ando_apply_sum hA (box B) (fun t => c t * z ^ t.2.1) (fun t => t.1) (fun t => t.2.2)
    (fun w₁ w₃ hw₁ hw₃ => ?_)
  have := hS w₁ z w₃ hw₁ hz.le hw₃
  unfold polyEval at this
  convert this using 2
  refine sum_congr rfl (fun t _ => ?_); ring

/-- Operator step in `z₃`. -/
theorem norm_polyOp_band_thd {T₁ T₂ T₃ : E →L[ℂ] E} (h₃ : ‖T₃‖ ≤ 1)
    (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃) (hA : AndoPair T₁ T₂)
    {B m n q : ℕ} (c : ℕ × ℕ × ℕ → ℂ) (hband : ∀ t ∈ box B, c t ≠ 0 → m ≤ t.2.2 ∧ t.2.2 ≤ n)
    (hq : n + 1 ≤ q * (m + 1)) {S : ℝ} (hS : SupBound B c S) :
    ‖polyOp B c T₁ T₂ T₃‖ ≤ S * ((∑ l ∈ range q, cbc l ^ 2 : ℚ) : ℝ) := by
  refine norm_sum_le_of_band h₃ (box B) c (fun t => T₁ ^ t.1 * T₂ ^ t.2.1)
    (fun t _ => (h₁₃.symm.pow_right _).mul_right (h₂₃.symm.pow_right _)) (fun t => t.2.2)
    hband hq (fun z hz => ?_)
  refine ando_apply_sum hA (box B) (fun t => c t * z ^ t.2.2) (fun t => t.1) (fun t => t.2.1)
    (fun w₁ w₂ hw₁ hw₂ => ?_)
  have := hS w₁ w₂ z hw₁ hw₂ hz.le
  unfold polyEval at this
  convert this using 2
  refine sum_congr rfl (fun t _ => ?_); ring

/-- **Explicit logarithmic law** (Hartz, Proposition 3.1, `d = 3`): for commuting `T₁, T₂, T₃`
with `‖T₃‖ ≤ 1` and `(T₁, T₂)` satisfying Andô's inequality, every polynomial with exponents
in `{0,…,B}³` satisfies `‖p(T)‖ ≤ (∑_{l ≤ B} c_l²) ‖p‖_∞ ≤ (4/3 + (log B)/3) ‖p‖_∞`.
No homogeneity is required. -/
theorem norm_polyOp_le_log {T₁ T₂ T₃ : E →L[ℂ] E} (h₃ : ‖T₃‖ ≤ 1)
    (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃) (hA : AndoPair T₁ T₂)
    {B : ℕ} (c : ℕ × ℕ × ℕ → ℂ) {S : ℝ} (hS : SupBound B c S) :
    ‖polyOp B c T₁ T₂ T₃‖ ≤ (4 / 3 + Real.log B / 3) * S := by
  have h := norm_polyOp_band_thd h₃ h₁₃ h₂₃ hA (m := 0) (n := B) (q := B + 1) c
    (fun t ht _ => ⟨Nat.zero_le _,
      Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 (mem_product.1 ht).2).2)⟩) (by omega) hS
  calc _ ≤ _ := h
    _ ≤ S * (4 / 3 + Real.log B / 3) := mul_le_mul_of_nonneg_left (sum_sq_cbc_le_log B) hS.nonneg
    _ = _ := mul_comm _ _

/-- **Band-limited inhomogeneous bound** (explicit form of Hartz, Theorem 3.4, `d = 3`).
If every monomial of `p` has total degree in `[m, n]` (`m ≥ 1`), `b = ⌊(m-1)/3⌋ + 1`,
`a = ⌊b/3⌋`, and `n + 1 ≤ q₁ (a + 2)`, `n + 1 ≤ q₃ (b + 1)`, then
`‖p(T)‖ ≤ (9 K_{q₁} + 4 K_{q₃}) ‖p‖_∞` for commuting contractions whose pairs satisfy Andô's
inequality. -/
theorem norm_polyOp_le_of_band {T₁ T₂ T₃ : E →L[ℂ] E} (h₁ : ‖T₁‖ ≤ 1) (h₂ : ‖T₂‖ ≤ 1)
    (h₃ : ‖T₃‖ ≤ 1) (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃)
    (hA₁₂ : AndoPair T₁ T₂) (hA₁₃ : AndoPair T₁ T₃) (hA₂₃ : AndoPair T₂ T₃)
    {B m n q₁ q₃ : ℕ} (hm : 1 ≤ m) (hq₁ : n + 1 ≤ q₁ * (((m - 1) / 3 + 1) / 3 + 2))
    (hq₃ : n + 1 ≤ q₃ * ((m - 1) / 3 + 2)) (c : ℕ × ℕ × ℕ → ℂ)
    (hc : ∀ t ∈ box B, c t ≠ 0 → m ≤ deg t ∧ deg t ≤ n) {S : ℝ} (hS : SupBound B c S) :
    ‖polyOp B c T₁ T₂ T₃‖ ≤ (9 * ((∑ l ∈ range q₁, cbc l ^ 2 : ℚ) : ℝ)
      + 4 * ((∑ l ∈ range q₃, cbc l ^ 2 : ℚ) : ℝ)) * S := by
  set b := (m - 1) / 3 + 1 with hb
  set a := b / 3 with ha
  have hb0 : 0 < b := by omega
  have h3 : 3 * a ≤ b := by omega
  set φ : ℕ → ℂ := fun k => (dlvpCoeff a b k : ℂ) with hφ
  have hφM : IsMultiplier B φ 2 := isMultiplier_dlvp B hb0 h3
  have hψM : IsMultiplier B (fun k => 1 - φ k) (1 + 2) := isMultiplier_one_sub hφM
  have hφ1 : ∀ k, k ≤ a → 1 - φ k = 0 := by
    intro k hk; simp [hφ, dlvpCoeff_eq_one (by omega : a < b) hk]
  have hφ0 : ∀ k, b ≤ k → φ k = 0 := by
    intro k hk; simp [hφ, dlvpCoeff_eq_zero hk (by omega : a < b)]
  set c₁ : ℕ × ℕ × ℕ → ℂ := fun t => (1 - φ t.1) * c t with hc₁
  set d : ℕ × ℕ × ℕ → ℂ := fun t => (1 - φ t.2.1) * c t with hd
  set c₂ : ℕ × ℕ × ℕ → ℂ := fun t => φ t.1 * d t with hc₂
  set d' : ℕ × ℕ × ℕ → ℂ := fun t => φ t.2.1 * c t with hd'
  set c₃ : ℕ × ℕ × ℕ → ℂ := fun t => φ t.1 * d' t with hc₃
  have hsplit : polyOp B c T₁ T₂ T₃
      = polyOp B c₁ T₁ T₂ T₃ + polyOp B c₂ T₁ T₂ T₃ + polyOp B c₃ T₁ T₂ T₃ := by
    unfold polyOp
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl (fun t _ => ?_)
    rw [← add_smul, ← add_smul]
    congr 1
    simp only [hc₁, hc₂, hc₃, hd, hd']
    ring
  have hS₁ : SupBound B c₁ ((1 + 2) * S) := supBound_mult_fst hψM hS
  have hSd : SupBound B d ((1 + 2) * S) := supBound_mult_snd hψM hS
  have hS₂ : SupBound B c₂ (2 * ((1 + 2) * S)) := supBound_mult_fst hφM hSd
  have hSd' : SupBound B d' (2 * S) := supBound_mult_snd hφM hS
  have hS₃ : SupBound B c₃ (2 * (2 * S)) := supBound_mult_fst hφM hSd'
  have hb₁ : ∀ t ∈ box B, c₁ t ≠ 0 → a + 1 ≤ t.1 ∧ t.1 ≤ n := by
    intro t ht h
    have hct : c t ≠ 0 := fun h0 => h (by simp only [hc₁]; rw [h0, mul_zero])
    have := (hc t ht hct).2
    refine ⟨?_, by unfold deg at this; omega⟩
    by_contra hk
    exact h (by simp only [hc₁]; rw [hφ1 t.1 (by omega), zero_mul])
  have hb₂ : ∀ t ∈ box B, c₂ t ≠ 0 → a + 1 ≤ t.2.1 ∧ t.2.1 ≤ n := by
    intro t ht h
    have hct : c t ≠ 0 := fun h0 => h (by simp only [hc₂, hd]; rw [h0, mul_zero, mul_zero])
    have := (hc t ht hct).2
    refine ⟨?_, by unfold deg at this; omega⟩
    by_contra hk
    exact h (by simp only [hc₂, hd]; rw [hφ1 t.2.1 (by omega), zero_mul, mul_zero])
  have hb₃ : ∀ t ∈ box B, c₃ t ≠ 0 → b ≤ t.2.2 ∧ t.2.2 ≤ n := by
    intro t ht h
    have hct : c t ≠ 0 := fun h0 => h (by simp only [hc₃, hd']; rw [h0, mul_zero, mul_zero])
    have hdeg := hc t ht hct
    have hk₁ : t.1 < b := by
      by_contra hk; exact h (by simp only [hc₃]; rw [hφ0 t.1 (by omega), zero_mul])
    have hk₂ : t.2.1 < b := by
      by_contra hk
      exact h (by simp only [hc₃, hd']; rw [hφ0 t.2.1 (by omega), zero_mul, mul_zero])
    unfold deg at hdeg
    constructor <;> omega
  have n₁ := norm_polyOp_band_fst h₁ h₁₂ h₁₃ hA₂₃ c₁ hb₁ (q := q₁) (by omega) hS₁
  have n₂ := norm_polyOp_band_snd h₂ h₁₂ h₂₃ hA₁₃ c₂ hb₂ (q := q₁) (by omega) hS₂
  have n₃ := norm_polyOp_band_thd h₃ h₁₃ h₂₃ hA₁₂ c₃ hb₃ (q := q₃) (by omega) hS₃
  rw [hsplit]
  calc ‖polyOp B c₁ T₁ T₂ T₃ + polyOp B c₂ T₁ T₂ T₃ + polyOp B c₃ T₁ T₂ T₃‖
      ≤ ‖polyOp B c₁ T₁ T₂ T₃‖ + ‖polyOp B c₂ T₁ T₂ T₃‖ + ‖polyOp B c₃ T₁ T₂ T₃‖ :=
        norm_add₃_le
    _ ≤ (1 + 2) * S * ((∑ l ∈ range q₁, cbc l ^ 2 : ℚ) : ℝ)
        + 2 * ((1 + 2) * S) * ((∑ l ∈ range q₁, cbc l ^ 2 : ℚ) : ℝ)
        + 2 * (2 * S) * ((∑ l ∈ range q₃, cbc l ^ 2 : ℚ) : ℝ) :=
        add_le_add (add_le_add n₁ n₂) n₃
    _ = _ := by ring

/-- **Dyadic packets**: if the total degrees of `p` lie in `[m, n]` with `1 ≤ m` and
`n ≤ 4m`, then `‖p(T)‖ ≤ bandConstant · ‖p‖_∞` with `bandConstant < 27.5`. -/
theorem norm_polyOp_le_of_dyadic_band {T₁ T₂ T₃ : E →L[ℂ] E} (h₁ : ‖T₁‖ ≤ 1) (h₂ : ‖T₂‖ ≤ 1)
    (h₃ : ‖T₃‖ ≤ 1) (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃)
    (hA₁₂ : AndoPair T₁ T₂) (hA₁₃ : AndoPair T₁ T₃) (hA₂₃ : AndoPair T₂ T₃)
    {B m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ 4 * m) (c : ℕ × ℕ × ℕ → ℂ)
    (hc : ∀ t ∈ box B, c t ≠ 0 → m ≤ deg t ∧ deg t ≤ n) {S : ℝ} (hS : SupBound B c S) :
    ‖polyOp B c T₁ T₂ T₃‖ ≤ bandConstant * S :=
  norm_polyOp_le_of_band h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hA₁₂ hA₁₃ hA₂₃ (q₁ := 36) (q₃ := 12) hm
    (by omega) (by omega) c hc hS

end Poly

section Besov

/-- The doubling de la Vallée-Poussin coefficients `V_M(k)`: `1` for `k ≤ M`, `0` for
`k ≥ 2M`. -/
noncomputable def dlvpDouble (M k : ℕ) : ℂ := (dlvpCoeff M (2 * M) k : ℂ)

/-- Radial dyadic packet multipliers: `W_0 = V_1 - δ_0`, `W_{s+1} = V_{2^{s+1}} - V_{2^s}`. -/
noncomputable def packetCoeff : ℕ → ℕ → ℂ
  | 0, k => dlvpDouble 1 k - (if k = 0 then 1 else 0)
  | s + 1, k => dlvpDouble (2 ^ (s + 1)) k - dlvpDouble (2 ^ s) k

theorem dlvpDouble_eq_one {M k : ℕ} (hM : 0 < M) (hk : k ≤ M) : dlvpDouble M k = 1 := by
  simp [dlvpDouble, dlvpCoeff_eq_one (by omega : M < 2 * M) hk]

theorem dlvpDouble_eq_zero {M k : ℕ} (hM : 0 < M) (hk : 2 * M ≤ k) : dlvpDouble M k = 0 := by
  simp [dlvpDouble, dlvpCoeff_eq_zero hk (by omega : M < 2 * M)]

/-- Telescoping: `δ_0 + ∑_{s ≤ L} W_s = V_{2^L}`. -/
theorem packet_telescope (L k : ℕ) :
    (if k = 0 then (1 : ℂ) else 0) + ∑ s ∈ range (L + 1), packetCoeff s k = dlvpDouble (2 ^ L) k := by
  induction L with
  | zero => simp [packetCoeff]
  | succ L ih =>
    rw [sum_range_succ, ← add_assoc, ih]
    simp only [packetCoeff]
    ring

theorem packetCoeff_zero_band {k : ℕ} (h : packetCoeff 0 k ≠ 0) : k = 1 := by
  by_contra hk
  apply h
  simp only [packetCoeff]
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; rw [dlvpDouble_eq_one one_pos (Nat.zero_le 1)]; simp
  · rw [dlvpDouble_eq_zero one_pos (by omega)]; simp [show k ≠ 0 by omega]

theorem packetCoeff_succ_band {s k : ℕ} (h : packetCoeff (s + 1) k ≠ 0) :
    2 ^ s ≤ k ∧ k ≤ 4 * 2 ^ s := by
  have hp : 0 < 2 ^ s := by positivity
  have e : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
  by_contra hk
  apply h
  simp only [packetCoeff]
  rcases le_or_gt k (2 ^ s) with hk' | hk'
  · rw [dlvpDouble_eq_one (by positivity) (by omega), dlvpDouble_eq_one hp hk', sub_self]
  · rw [dlvpDouble_eq_zero (by positivity) (by omega), dlvpDouble_eq_zero hp (by omega),
      sub_self]

theorem isMultiplier_mono {n : ℕ} {μ : ℕ → ℂ} {L L' : ℝ} (h : IsMultiplier n μ L)
    (hL : L ≤ L') : IsMultiplier n μ L' := by
  intro C S hS z hz
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by simp))
  exact (h C S hS z hz).trans (mul_le_mul_of_nonneg_right hL hS0)

theorem isMultiplier_packet (n s : ℕ) : IsMultiplier n (packetCoeff s) 6 := by
  cases s with
  | zero =>
    have h := isMultiplier_sub (isMultiplier_dlvp_double n one_pos) (isMultiplier_delta n)
    exact isMultiplier_mono (by convert h using 1; funext k; simp [packetCoeff, dlvpDouble]) (by norm_num)
    
  | succ s =>
    have h := isMultiplier_sub (isMultiplier_dlvp_double n (pow_pos two_pos (s + 1)))
      (isMultiplier_dlvp_double n (pow_pos two_pos s))
    exact isMultiplier_mono (by convert h using 1; funext k; simp [packetCoeff, dlvpDouble]) (by norm_num)
    

/-- Each radial packet `p ⋆ W_s` has sup-norm at most `6 ‖p‖_∞`. -/
theorem supBound_packet {B : ℕ} {c : ℕ × ℕ × ℕ → ℂ} {S : ℝ} (hS : SupBound B c S) (s : ℕ) :
    SupBound B (fun t => packetCoeff s (deg t) * c t) (6 * S) :=
  supBound_mult_rad (isMultiplier_packet (3 * B) s) hS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem polyOp_add (B : ℕ) (c d : ℕ × ℕ × ℕ → ℂ) (T₁ T₂ T₃ : E →L[ℂ] E) :
    polyOp B (fun t => c t + d t) T₁ T₂ T₃ = polyOp B c T₁ T₂ T₃ + polyOp B d T₁ T₂ T₃ := by
  unfold polyOp; rw [← sum_add_distrib]; refine sum_congr rfl (fun t _ => add_smul _ _ _)

/-- Radial dyadic decomposition `p = p(0) + ∑_{s ≤ L} p ⋆ W_s` at the operator level. -/
theorem polyOp_eq_packets (B : ℕ) {N L : ℕ} (hNL : N ≤ 2 ^ L) (c : ℕ × ℕ × ℕ → ℂ)
    (hc : ∀ t ∈ box B, c t ≠ 0 → deg t ≤ N) (T₁ T₂ T₃ : E →L[ℂ] E) :
    polyOp B c T₁ T₂ T₃ = polyOp B (fun t => (if deg t = 0 then 1 else 0) * c t) T₁ T₂ T₃
      + ∑ s ∈ range (L + 1), polyOp B (fun t => packetCoeff s (deg t) * c t) T₁ T₂ T₃ := by
  unfold polyOp
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl (fun t ht => ?_)
  rw [← sum_smul, ← add_smul, ← sum_mul, ← add_mul, packet_telescope]
  by_cases h0 : c t = 0
  · simp [h0]
  · rw [dlvpDouble_eq_one (by positivity) ((hc t ht h0).trans hNL), one_mul]

theorem norm_polyOp_const_le (B : ℕ) (c : ℕ × ℕ × ℕ → ℂ) (T₁ T₂ T₃ : E →L[ℂ] E) :
    ‖polyOp B (fun t => (if deg t = 0 then 1 else 0) * c t) T₁ T₂ T₃‖ ≤ ‖c (0, 0, 0)‖ := by
  unfold polyOp
  rw [sum_eq_single (0, 0, 0)]
  · simp only [deg, add_zero, ite_true, one_mul, pow_zero, mul_one]
    refine (norm_smul_le (c (0, 0, 0)) (1 : E →L[ℂ] E)).trans ?_
    have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg (c (0, 0, 0))]
  · intro t _ ht
    have : deg t ≠ 0 := by
      rcases t with ⟨a, b, d⟩
      unfold deg; intro h; apply ht; simp only at h; congr <;> omega
    simp [this]
  · intro h; simp at h

variable [CompleteSpace E]

/-- **Discrete radial Besov bound** (explicit form of the proof of Hartz, Corollary 3.7,
`d = 3`): `‖p(T)‖ ≤ |p(0)| + bandConstant · ∑_{s ≤ L} ‖p ⋆ W_s‖_∞` whenever all total
degrees are `≤ N ≤ 2^L`; here `S_s` is any bound for `p ⋆ W_s` on the closed tridisk. -/
theorem norm_polyOp_le_besov {T₁ T₂ T₃ : E →L[ℂ] E} (h₁ : ‖T₁‖ ≤ 1) (h₂ : ‖T₂‖ ≤ 1)
    (h₃ : ‖T₃‖ ≤ 1) (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃)
    (hA₁₂ : AndoPair T₁ T₂) (hA₁₃ : AndoPair T₁ T₃) (hA₂₃ : AndoPair T₂ T₃)
    {B N L : ℕ} (hNL : N ≤ 2 ^ L) (c : ℕ × ℕ × ℕ → ℂ) (hc : ∀ t ∈ box B, c t ≠ 0 → deg t ≤ N)
    (Sp : ℕ → ℝ) (hSp : ∀ s ∈ range (L + 1),
      SupBound B (fun t => packetCoeff s (deg t) * c t) (Sp s)) :
    ‖polyOp B c T₁ T₂ T₃‖ ≤ ‖c (0, 0, 0)‖ + bandConstant * ∑ s ∈ range (L + 1), Sp s := by
  rw [polyOp_eq_packets B hNL c hc]
  refine (norm_add_le _ _).trans (add_le_add (norm_polyOp_const_le B c T₁ T₂ T₃) ?_)
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum (fun s hs => ?_)
  have hnz : ∀ t, packetCoeff s (deg t) * c t ≠ 0 → packetCoeff s (deg t) ≠ 0 :=
    fun t h h0 => h (by rw [h0, zero_mul])
  cases s with
  | zero =>
    refine norm_polyOp_le_of_dyadic_band h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hA₁₂ hA₁₃ hA₂₃ (m := 1) (n := 4)
      le_rfl (by norm_num) _ (fun t _ h => ?_) (hSp 0 hs)
    have := packetCoeff_zero_band (hnz t h); omega
  | succ s =>
    refine norm_polyOp_le_of_dyadic_band h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hA₁₂ hA₁₃ hA₂₃ (m := 2 ^ s)
      (n := 4 * 2 ^ s) (Nat.one_le_two_pow) le_rfl _ (fun t _ h => packetCoeff_succ_band (hnz t h))
      (hSp _ hs)

/-- **Logarithmic degree law from the Besov bound**: for every polynomial of total degree
`≤ N`, `‖p(T)‖ ≤ (1 + 6 · bandConstant · (⌈log₂ N⌉ + 1)) ‖p‖_∞`, and `6 · bandConstant < 165`. -/
theorem norm_polyOp_le_clog {T₁ T₂ T₃ : E →L[ℂ] E} (h₁ : ‖T₁‖ ≤ 1) (h₂ : ‖T₂‖ ≤ 1)
    (h₃ : ‖T₃‖ ≤ 1) (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃)
    (hA₁₂ : AndoPair T₁ T₂) (hA₁₃ : AndoPair T₁ T₃) (hA₂₃ : AndoPair T₂ T₃)
    {B N : ℕ} (c : ℕ × ℕ × ℕ → ℂ) (hc : ∀ t ∈ box B, c t ≠ 0 → deg t ≤ N) {S : ℝ}
    (hS : SupBound B c S) :
    ‖polyOp B c T₁ T₂ T₃‖ ≤ (1 + 6 * bandConstant * (Nat.clog 2 N + 1)) * S := by
  have h := norm_polyOp_le_besov h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hA₁₂ hA₁₃ hA₂₃
    (Nat.le_pow_clog one_lt_two N) c hc (fun _ => 6 * S) (fun s _ => supBound_packet hS s)
  have h0 : ‖c (0, 0, 0)‖ ≤ S := by rw [← polyEval_zero B c]; exact hS 0 0 0 (by simp) (by simp) (by simp)
  rw [sum_const, card_range, nsmul_eq_mul] at h
  push_cast at h
  have hb := bandConstant_nonneg
  have hS0 := hS.nonneg
  nlinarith

theorem six_mul_bandConstant_lt : 6 * bandConstant < 165 := by
  have := bandConstant_lt; linarith

end Besov

section FoguelHankel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The lower-triangular operator `[[rV, 0], [H, rW]]` is a contraction on the Hilbert sum
`E ⊕₂ F`: `‖rVx‖² + ‖Hx + rWy‖² ≤ ‖x‖² + ‖y‖²` for all `x, y`. -/
def IsBlockContraction (r : ℝ) (V : E →L[ℂ] E) (H : E →L[ℂ] F) (W : F →L[ℂ] F) : Prop :=
  ∀ x y, ‖(r : ℂ) • V x‖ ^ 2 + ‖H x + (r : ℂ) • W y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2

/-- Sufficiency in Hartz, Lemma 3.8 (valid for any contractions `V`, `W`):
`‖H‖ ≤ 1 - r²` implies that `[[rV, 0], [H, rW]]` is a contraction. -/
theorem isBlockContraction_of_norm_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {V : E →L[ℂ] E} {H : E →L[ℂ] F} {W : F →L[ℂ] F} (hV : ‖V‖ ≤ 1) (hW : ‖W‖ ≤ 1)
    (hH : ‖H‖ ≤ 1 - r ^ 2) : IsBlockContraction r V H W := by
  intro x y
  set X := ‖x‖
  set Y := ‖y‖
  have hX : 0 ≤ X := norm_nonneg _
  have hY : 0 ≤ Y := norm_nonneg _
  have hu : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hrc : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  have h1 : ‖(r : ℂ) • V x‖ ≤ r * X := by
    rw [norm_smul, hrc]
    exact mul_le_mul_of_nonneg_left ((V.le_opNorm x).trans (by nlinarith [norm_nonneg x])) hr0
  have h2 : ‖H x + (r : ℂ) • W y‖ ≤ (1 - r ^ 2) * X + r * Y := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (H.le_opNorm x).trans (mul_le_mul_of_nonneg_right hH hX)
    · rw [norm_smul, hrc]
      exact mul_le_mul_of_nonneg_left ((W.le_opNorm y).trans (by nlinarith [norm_nonneg y])) hr0
  have h1' := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h2' := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have key : (r * X) ^ 2 + ((1 - r ^ 2) * X + r * Y) ^ 2 + (1 - r ^ 2) * (r * X - Y) ^ 2
      = X ^ 2 + Y ^ 2 := by ring
  nlinarith [mul_nonneg hu (sq_nonneg (r * X - Y))]

variable [CompleteSpace E] [CompleteSpace F]

/-- The adjoint of a co-isometry is an isometry. -/
theorem norm_adjoint_apply_of_coisometry {W : F →L[ℂ] F}
    (hW : ∀ y, W (ContinuousLinearMap.adjoint W y) = y) (y : F) :
    ‖ContinuousLinearMap.adjoint W y‖ = ‖y‖ := by
  have h := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left
    (ContinuousLinearMap.adjoint W) y
  rw [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply, hW,
    inner_self_eq_norm_sq (𝕜 := ℂ)] at h
  rwa [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h

omit [CompleteSpace E] in
/-- Necessity in Hartz, Lemma 3.8: if `V` is an isometry, `W` a co-isometry, `0 ≤ r < 1`
and `[[rV, 0], [H, rW]]` is a contraction, then `‖H‖ ≤ 1 - r²`. (Test vector
`y = r(1-r²)⁻¹ W* H x`.) -/
theorem norm_le_of_isBlockContraction {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {V : E →L[ℂ] E} {H : E →L[ℂ] F} {W : F →L[ℂ] F} (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hW : ∀ y, W (ContinuousLinearMap.adjoint W y) = y) (hT : IsBlockContraction r V H W) :
    ‖H‖ ≤ 1 - r ^ 2 := by
  set u := 1 - r ^ 2 with hu
  have hu0 : 0 < u := by nlinarith
  refine ContinuousLinearMap.opNorm_le_bound _ hu0.le (fun x => ?_)
  set t : ℝ := r / u with ht
  have ht0 : 0 ≤ t := div_nonneg hr0 hu0.le
  set y : F := (t : ℂ) • ContinuousLinearMap.adjoint W (H x) with hy
  have hWy : W y = (t : ℂ) • H x := by rw [hy, map_smul, hW]
  have hny : ‖y‖ = t * ‖H x‖ := by
    rw [hy, norm_smul, norm_adjoint_apply_of_coisometry hW, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht0]
  have hsum : H x + (r : ℂ) • W y = ((1 + r * t : ℝ) : ℂ) • H x := by
    rw [hWy, smul_smul]; push_cast; rw [add_smul, one_smul]
  have h := hT x y
  rw [hsum, norm_smul, norm_smul, hV, hny, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr0,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + r * t)] at h
  set h0 := ‖H x‖
  set X := ‖x‖
  have hid : (1 + r * t) ^ 2 - t ^ 2 = 1 / u := by
    rw [ht]; field_simp; rw [hu]; ring
  have h3 : (1 / u) * h0 ^ 2 ≤ u * X ^ 2 := by
    rw [← hid]; nlinarith
  have h4 : h0 ^ 2 ≤ (u * X) ^ 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hu0] at h3
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h4

omit [CompleteSpace E] in
/-- **Hartz, Lemma 3.8.** For an isometry `V`, a co-isometry `W`, `H : E → F` and
`0 ≤ r < 1`, the operator `[[rV, 0], [H, rW]]` on `E ⊕₂ F` is a contraction iff
`r² + ‖H‖ ≤ 1`. -/
theorem isBlockContraction_iff {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {V : E →L[ℂ] E} {H : E →L[ℂ] F} {W : F →L[ℂ] F} (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hW : ∀ y, W (ContinuousLinearMap.adjoint W y) = y) :
    IsBlockContraction r V H W ↔ r ^ 2 + ‖H‖ ≤ 1 := by
  constructor
  · intro h; have := norm_le_of_isBlockContraction hr0 hr1 hV hW h; linarith
  · intro h
    have hVn : ‖V‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by rw [hV, one_mul])
    have hWn : ‖W‖ ≤ 1 := by
      have : ‖ContinuousLinearMap.adjoint W‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one
          (fun y => by rw [norm_adjoint_apply_of_coisometry hW, one_mul])
      rwa [LinearIsometryEquiv.norm_map] at this
    exact isBlockContraction_of_norm_le hr0 hr1.le hVn hWn (by linarith)

end FoguelHankel

section Blocks

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The lower-triangular block operator `[[A, 0], [B, C]]` on `E × F`. -/
def blk (A : E →L[ℂ] E) (B : E →L[ℂ] F) (C : F →L[ℂ] F) : E × F →L[ℂ] E × F :=
  (A.comp (ContinuousLinearMap.fst ℂ E F)).prod
    (B.comp (ContinuousLinearMap.fst ℂ E F) + C.comp (ContinuousLinearMap.snd ℂ E F))

@[simp] theorem blk_apply (A : E →L[ℂ] E) (B : E →L[ℂ] F) (C : F →L[ℂ] F) (p : E × F) :
    blk A B C p = (A p.1, B p.1 + C p.2) := rfl

theorem blk_mul (A A' : E →L[ℂ] E) (B B' : E →L[ℂ] F) (C C' : F →L[ℂ] F) :
    blk A B C * blk A' B' C' = blk (A * A') (B ∘L A' + C ∘L B') (C * C') := by
  refine ContinuousLinearMap.ext (fun p => ?_)
  refine Prod.ext ?_ ?_
  · simp
  · simp [add_assoc]

theorem blk_one : (1 : E × F →L[ℂ] E × F) = blk 1 0 1 := by
  refine ContinuousLinearMap.ext (fun p => ?_)
  simp

theorem sum_smul_blk {ι : Type*} (s : Finset ι) (e : ι → ℂ) (A : ι → E →L[ℂ] E)
    (B : ι → E →L[ℂ] F) (C : ι → F →L[ℂ] F) :
    ∑ t ∈ s, e t • blk (A t) (B t) (C t)
      = blk (∑ t ∈ s, e t • A t) (∑ t ∈ s, e t • B t) (∑ t ∈ s, e t • C t) := by
  refine ContinuousLinearMap.ext (fun p => ?_)
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, sum_add_distrib]

/-- `H A = C H` propagates to powers: `Cⁿ H = H Aⁿ`. -/
theorem pow_comp_of_intertwine {A : E →L[ℂ] E} {H : E →L[ℂ] F} {C : F →L[ℂ] F}
    (h : H ∘L A = C ∘L H) (n : ℕ) : (C ^ n) ∘L H = H ∘L (A ^ n) := by
  induction n with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc, ← h, ← ContinuousLinearMap.comp_assoc, ih,
      ContinuousLinearMap.comp_assoc]

/-- Powers of a Foguel–Hankel block: `[[A,0],[H,C]]ⁿ = [[Aⁿ,0],[n H Aⁿ⁻¹, Cⁿ]]`. -/
theorem blk_pow {A : E →L[ℂ] E} {H : E →L[ℂ] F} {C : F →L[ℂ] F} (h : H ∘L A = C ∘L H)
    (n : ℕ) : blk A H C ^ n = blk (A ^ n) ((n : ℂ) • (H ∘L (A ^ (n - 1)))) (C ^ n) := by
  induction n with
  | zero => simp [blk_one]
  | succ n ih =>
    rw [pow_succ, ih, blk_mul, ← pow_succ, ← pow_succ, pow_comp_of_intertwine h]
    congr 1
    rcases n with _ | m
    · simp
    · simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc,
        Nat.add_sub_cancel]
      rw [← ContinuousLinearMap.mul_def, ← pow_succ]
      push_cast
      rw [add_smul (m + 1 : ℂ) 1, one_smul]

/-- The block form of a monomial `T₁ᵃ T₂ᵇ T₃ᶜ` in three Foguel–Hankel blocks. -/
theorem blk_monomial {A₁ A₂ A₃ : E →L[ℂ] E} {H₁ H₂ H₃ : E →L[ℂ] F} {C₁ C₂ C₃ : F →L[ℂ] F}
    (h₁₁ : H₁ ∘L A₁ = C₁ ∘L H₁) (h₂₂ : H₂ ∘L A₂ = C₂ ∘L H₂) (h₃₃ : H₃ ∘L A₃ = C₃ ∘L H₃)
    (h₂₁ : H₂ ∘L A₁ = C₁ ∘L H₂) (h₃₁ : H₃ ∘L A₁ = C₁ ∘L H₃) (h₃₂ : H₃ ∘L A₂ = C₂ ∘L H₃)
    (a b c : ℕ) :
    blk A₁ H₁ C₁ ^ a * blk A₂ H₂ C₂ ^ b * blk A₃ H₃ C₃ ^ c
      = blk (A₁ ^ a * A₂ ^ b * A₃ ^ c)
          ((a : ℂ) • (H₁ ∘L (A₁ ^ (a - 1) * A₂ ^ b * A₃ ^ c))
            + (b : ℂ) • (H₂ ∘L (A₁ ^ a * A₂ ^ (b - 1) * A₃ ^ c))
            + (c : ℂ) • (H₃ ∘L (A₁ ^ a * A₂ ^ b * A₃ ^ (c - 1))))
          (C₁ ^ a * C₂ ^ b * C₃ ^ c) := by
  rw [blk_pow h₁₁, blk_pow h₂₂, blk_pow h₃₃, blk_mul, blk_mul]
  congr 1
  have e₂₁ : ∀ X : E →L[ℂ] E, (C₁ ^ a) ∘L (H₂ ∘L X) = H₂ ∘L ((A₁ ^ a) ∘L X) := by
    intro X; rw [← ContinuousLinearMap.comp_assoc, pow_comp_of_intertwine h₂₁,
      ContinuousLinearMap.comp_assoc]
  have e₃₁ : ∀ X : E →L[ℂ] E, (C₁ ^ a) ∘L (H₃ ∘L X) = H₃ ∘L ((A₁ ^ a) ∘L X) := by
    intro X; rw [← ContinuousLinearMap.comp_assoc, pow_comp_of_intertwine h₃₁,
      ContinuousLinearMap.comp_assoc]
  have e₃₂ : ∀ X : E →L[ℂ] E, (C₂ ^ b) ∘L (H₃ ∘L X) = H₃ ∘L ((A₂ ^ b) ∘L X) := by
    intro X; rw [← ContinuousLinearMap.comp_assoc, pow_comp_of_intertwine h₃₂,
      ContinuousLinearMap.comp_assoc]
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_assoc,
    e₂₁, e₃₁, e₃₂]

/-- Polynomial evaluation in three Foguel–Hankel blocks: the diagonal entries are `p(A)`,
`p(C)` and the corner is `∑_j H_j (∂_j p)(A)`. -/
theorem polyOp_blk {A₁ A₂ A₃ : E →L[ℂ] E} {H₁ H₂ H₃ : E →L[ℂ] F} {C₁ C₂ C₃ : F →L[ℂ] F}
    (h₁₁ : H₁ ∘L A₁ = C₁ ∘L H₁) (h₂₂ : H₂ ∘L A₂ = C₂ ∘L H₂) (h₃₃ : H₃ ∘L A₃ = C₃ ∘L H₃)
    (h₂₁ : H₂ ∘L A₁ = C₁ ∘L H₂) (h₃₁ : H₃ ∘L A₁ = C₁ ∘L H₃) (h₃₂ : H₃ ∘L A₂ = C₂ ∘L H₃)
    (B : ℕ) (c : ℕ × ℕ × ℕ → ℂ) :
    polyOp B c (blk A₁ H₁ C₁) (blk A₂ H₂ C₂) (blk A₃ H₃ C₃)
      = blk (polyOp B c A₁ A₂ A₃)
          (H₁ ∘L (∑ t ∈ box B, (c t * t.1) • (A₁ ^ (t.1 - 1) * A₂ ^ t.2.1 * A₃ ^ t.2.2))
            + H₂ ∘L (∑ t ∈ box B, (c t * t.2.1) • (A₁ ^ t.1 * A₂ ^ (t.2.1 - 1) * A₃ ^ t.2.2))
            + H₃ ∘L (∑ t ∈ box B, (c t * t.2.2) • (A₁ ^ t.1 * A₂ ^ t.2.1 * A₃ ^ (t.2.2 - 1))))
          (polyOp B c C₁ C₂ C₃) := by
  unfold polyOp
  simp only [blk_monomial h₁₁ h₂₂ h₃₃ h₂₁ h₃₁ h₃₂]
  rw [sum_smul_blk]
  congr 1
  simp only [smul_add, sum_add_distrib, ContinuousLinearMap.comp_finsetSum,
    ContinuousLinearMap.comp_smul, smul_smul]

/-- Von Neumann's inequality for a commuting triple, as an explicit hypothesis (for commuting
isometries it follows from Itô's unitary extension, which is not in Mathlib). -/
def VonNeumannTriple {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (V₁ V₂ V₃ : X →L[ℂ] X) : Prop :=
  ∀ (s : Finset (ℕ × ℕ × ℕ)) (e : ℕ × ℕ × ℕ → ℂ) (α β γ : ℕ × ℕ × ℕ → ℕ) (S : ℝ),
    (∀ w₁ w₂ w₃ : ℂ, ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 → ‖w₃‖ ≤ 1 →
      ‖∑ t ∈ s, e t * w₁ ^ α t * w₂ ^ β t * w₃ ^ γ t‖ ≤ S) →
    ‖∑ t ∈ s, e t • (V₁ ^ α t * V₂ ^ β t * V₃ ^ γ t)‖ ≤ S

end Blocks

section Cauchy

open Polynomial

/-- Discrete coefficient extraction on a circle of radius `ρ`. -/
theorem sum_eval_root_mul_inv (Q : ℂ[X]) {N : ℕ} (hN : 1 < N) (hQ : Q.natDegree < N) {ω : ℂ}
    (hω : IsPrimitiveRoot ω N) (ρ : ℂ) :
    ∑ i ∈ range N, Q.eval (ρ * ω ^ i) * ω⁻¹ ^ i = N * (ρ * Q.coeff 1) := by
  calc ∑ i ∈ range N, Q.eval (ρ * ω ^ i) * ω⁻¹ ^ i
      = ∑ i ∈ range N, ∑ j ∈ range N, Q.coeff j * ρ ^ j * (ω ^ j * ω⁻¹ ^ 1) ^ i := by
        refine sum_congr rfl (fun i _ => ?_)
        rw [eval_eq_sum_range' hQ, sum_mul]
        refine sum_congr rfl (fun j _ => ?_)
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, one_mul, mul_comm j i]
        ring
    _ = ∑ j ∈ range N, Q.coeff j * ρ ^ j * ∑ i ∈ range N, (ω ^ j * ω⁻¹ ^ 1) ^ i := by
        rw [sum_comm]; simp_rw [mul_sum]
    _ = ∑ j ∈ range N, Q.coeff j * ρ ^ j * (if j = 1 then (N : ℂ) else 0) :=
        sum_congr rfl (fun j hj => by rw [sum_pow_mul_inv_pow hω (mem_range.1 hj) hN])
    _ = N * (ρ * Q.coeff 1) := by
        rw [sum_eq_single 1 (fun j _ hj => by simp [hj]) (fun h => by simp at h; omega)]
        simp; ring

/-- **Cauchy estimate for polynomials** (discrete form): if `|P| ≤ S` on the closed unit disc
and `|z| < 1`, then `|P'(z)| ≤ S / (1 - |z|)`. -/
theorem norm_derivative_eval_le (P : ℂ[X]) {S : ℝ}
    (hS : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖P.eval v‖ ≤ S) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖P.derivative.eval z‖ ≤ S / (1 - ‖z‖) := by
  set Q := taylor z P with hQdef
  set N := Q.natDegree + 2 with hNdef
  have hN : 1 < N := by omega
  have hN0 : N ≠ 0 := by omega
  set ω := Complex.exp (2 * Real.pi * Complex.I / N)
  have hω : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN0
  have hω1 : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω.pow_eq_one hN0
  set ρ : ℝ := 1 - ‖z‖ with hρ
  have hρ0 : 0 < ρ := by linarith
  have h := sum_eval_root_mul_inv Q hN (by omega) hω (ρ : ℂ)
  rw [hQdef, taylor_coeff_one] at h
  have hb : ‖∑ i ∈ range N, (taylor z P).eval ((ρ : ℂ) * ω ^ i) * ω⁻¹ ^ i‖ ≤ N * S := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ range N, ‖(taylor z P).eval ((ρ : ℂ) * ω ^ i) * ω⁻¹ ^ i‖ ≤ S := by
      intro i _
      rw [norm_mul, norm_pow, norm_inv, hω1, inv_one, one_pow, mul_one, taylor_eval]
      apply hS
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, hω1, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρ0]
      linarith
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [h, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hρ0] at hb
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  rw [le_div_iff₀ hρ0]
  nlinarith

/-- Cauchy estimate for sums indexed by an arbitrary finite set:
`|∑ f_t κ_t z^{κ_t - 1}| ≤ S/(1-|z|)` when `|∑ f_t v^{κ_t}| ≤ S` on the closed disc. -/
theorem norm_sum_deriv_le {ι : Type*} (s : Finset ι) (κ : ι → ℕ) (f : ι → ℂ) {S : ℝ}
    (hS : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖∑ t ∈ s, f t * v ^ κ t‖ ≤ S) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖∑ t ∈ s, f t * κ t * z ^ (κ t - 1)‖ ≤ S / (1 - ‖z‖) := by
  set P : ℂ[X] := ∑ t ∈ s, C (f t) * X ^ κ t with hP
  have hev : ∀ v, P.eval v = ∑ t ∈ s, f t * v ^ κ t := by
    intro v; simp [hP, eval_finsetSum]
  have hder : P.derivative.eval z = ∑ t ∈ s, f t * κ t * z ^ (κ t - 1) := by
    simp [hP, eval_finsetSum, derivative_X_pow, mul_assoc]
  rw [← hder]
  exact norm_derivative_eval_le P (fun v hv => by rw [hev]; exact hS v hv) hz

end Cauchy

section FoguelBound

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem norm_smul_ofReal_le_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(r : ℂ) * w‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  nlinarith [norm_nonneg w]

theorem norm_smul_ofReal_le {r : ℝ} (h0 : 0 ≤ r) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(r : ℂ) * w‖ ≤ r := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  nlinarith [norm_nonneg w]

/-- Von Neumann's inequality transfers to the dilated triple `(r₁V₁, r₂V₂, r₃V₃)`. -/
theorem norm_polyOp_smul_le {V₁ V₂ V₃ : E →L[ℂ] E} (hV : VonNeumannTriple V₁ V₂ V₃)
    {r₁ r₂ r₃ : ℝ} (h₁ : 0 ≤ r₁) (h₁' : r₁ ≤ 1) (h₂ : 0 ≤ r₂) (h₂' : r₂ ≤ 1) (h₃ : 0 ≤ r₃)
    (h₃' : r₃ ≤ 1) {B : ℕ} {c : ℕ × ℕ × ℕ → ℂ} {S : ℝ} (hS : SupBound B c S) :
    ‖polyOp B c ((r₁ : ℂ) • V₁) ((r₂ : ℂ) • V₂) ((r₃ : ℂ) • V₃)‖ ≤ S := by
  have e : polyOp B c ((r₁ : ℂ) • V₁) ((r₂ : ℂ) • V₂) ((r₃ : ℂ) • V₃)
      = ∑ t ∈ box B, (c t * (r₁ : ℂ) ^ t.1 * (r₂ : ℂ) ^ t.2.1 * (r₃ : ℂ) ^ t.2.2)
          • (V₁ ^ t.1 * V₂ ^ t.2.1 * V₃ ^ t.2.2) := by
    unfold polyOp
    refine sum_congr rfl (fun t _ => ?_)
    rw [smul_pow, smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm, smul_smul]
    congr 1; ring
  rw [e]
  refine hV (box B) _ (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2) S
    (fun w₁ w₂ w₃ hw₁ hw₂ hw₃ => ?_)
  have := hS _ _ _ (norm_smul_ofReal_le_one h₁ h₁' hw₁) (norm_smul_ofReal_le_one h₂ h₂' hw₂)
    (norm_smul_ofReal_le_one h₃ h₃' hw₃)
  unfold polyEval at this
  convert this using 2
  refine sum_congr rfl (fun t _ => ?_); ring

theorem div_one_sub_le {r S ρ : ℝ} (hS : 0 ≤ S) (hr : r < 1) (hρ : ρ ≤ r) :
    S / (1 - ρ) ≤ S / (1 - r) :=
  div_le_div_of_nonneg_left hS (by linarith) (by linarith)

/-- Derivative in `z₁` at the dilated triple: `‖(∂₁p)(rV)‖ ≤ ‖p‖_∞ / (1 - r₁)`. -/
theorem norm_deriv_fst_le {V₁ V₂ V₃ : E →L[ℂ] E} (hV : VonNeumannTriple V₁ V₂ V₃)
    {r₁ r₂ r₃ : ℝ} (h₁ : 0 ≤ r₁) (h₁' : r₁ < 1) (h₂ : 0 ≤ r₂) (h₂' : r₂ ≤ 1) (h₃ : 0 ≤ r₃)
    (h₃' : r₃ ≤ 1) {B : ℕ} {c : ℕ × ℕ × ℕ → ℂ} {S : ℝ} (hS : SupBound B c S) :
    ‖∑ t ∈ box B, (c t * t.1) • (((r₁ : ℂ) • V₁) ^ (t.1 - 1) * ((r₂ : ℂ) • V₂) ^ t.2.1
      * ((r₃ : ℂ) • V₃) ^ t.2.2)‖ ≤ S / (1 - r₁) := by
  have e : ∑ t ∈ box B, (c t * t.1) • (((r₁ : ℂ) • V₁) ^ (t.1 - 1) * ((r₂ : ℂ) • V₂) ^ t.2.1
      * ((r₃ : ℂ) • V₃) ^ t.2.2)
      = ∑ t ∈ box B, (c t * t.1 * (r₁ : ℂ) ^ (t.1 - 1) * (r₂ : ℂ) ^ t.2.1 * (r₃ : ℂ) ^ t.2.2)
          • (V₁ ^ (t.1 - 1) * V₂ ^ t.2.1 * V₃ ^ t.2.2) := by
    refine sum_congr rfl (fun t _ => ?_)
    rw [smul_pow, smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm, smul_smul]
    congr 1; ring
  rw [e]
  refine hV (box B) _ (fun t => t.1 - 1) (fun t => t.2.1) (fun t => t.2.2) _
    (fun w₁ w₂ w₃ hw₁ hw₂ hw₃ => ?_)
  have hz : ‖(r₁ : ℂ) * w₁‖ < 1 := (norm_smul_ofReal_le h₁ hw₁).trans_lt h₁'
  have h := norm_sum_deriv_le (box B) (fun t => t.1)
    (fun t => c t * ((r₂ : ℂ) * w₂) ^ t.2.1 * ((r₃ : ℂ) * w₃) ^ t.2.2) (S := S)
    (fun v hv => by
      have := hS v _ _ hv (norm_smul_ofReal_le_one h₂ h₂' hw₂)
        (norm_smul_ofReal_le_one h₃ h₃' hw₃)
      unfold polyEval at this
      exact (le_of_eq (congrArg norm (sum_congr rfl (fun t _ => by ring)))).trans this) hz
  exact (le_of_eq (congrArg norm (sum_congr rfl (fun t _ => by ring)))).trans
    (h.trans (div_one_sub_le hS.nonneg h₁' (norm_smul_ofReal_le h₁ hw₁)))

/-- Derivative in `z₂` at the dilated triple. -/
theorem norm_deriv_snd_le {V₁ V₂ V₃ : E →L[ℂ] E} (hV : VonNeumannTriple V₁ V₂ V₃)
    {r₁ r₂ r₃ : ℝ} (h₁ : 0 ≤ r₁) (h₁' : r₁ ≤ 1) (h₂ : 0 ≤ r₂) (h₂' : r₂ < 1) (h₃ : 0 ≤ r₃)
    (h₃' : r₃ ≤ 1) {B : ℕ} {c : ℕ × ℕ × ℕ → ℂ} {S : ℝ} (hS : SupBound B c S) :
    ‖∑ t ∈ box B, (c t * t.2.1) • (((r₁ : ℂ) • V₁) ^ t.1 * ((r₂ : ℂ) • V₂) ^ (t.2.1 - 1)
      * ((r₃ : ℂ) • V₃) ^ t.2.2)‖ ≤ S / (1 - r₂) := by
  have e : ∑ t ∈ box B, (c t * t.2.1) • (((r₁ : ℂ) • V₁) ^ t.1 * ((r₂ : ℂ) • V₂) ^ (t.2.1 - 1)
      * ((r₃ : ℂ) • V₃) ^ t.2.2)
      = ∑ t ∈ box B, (c t * t.2.1 * (r₁ : ℂ) ^ t.1 * (r₂ : ℂ) ^ (t.2.1 - 1) * (r₃ : ℂ) ^ t.2.2)
          • (V₁ ^ t.1 * V₂ ^ (t.2.1 - 1) * V₃ ^ t.2.2) := by
    refine sum_congr rfl (fun t _ => ?_)
    rw [smul_pow, smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm, smul_smul]
    congr 1; ring
  rw [e]
  refine hV (box B) _ (fun t => t.1) (fun t => t.2.1 - 1) (fun t => t.2.2) _
    (fun w₁ w₂ w₃ hw₁ hw₂ hw₃ => ?_)
  have hz : ‖(r₂ : ℂ) * w₂‖ < 1 := (norm_smul_ofReal_le h₂ hw₂).trans_lt h₂'
  have h := norm_sum_deriv_le (box B) (fun t => t.2.1)
    (fun t => c t * ((r₁ : ℂ) * w₁) ^ t.1 * ((r₃ : ℂ) * w₃) ^ t.2.2) (S := S)
    (fun v hv => by
      have := hS _ v _ (norm_smul_ofReal_le_one h₁ h₁' hw₁) hv
        (norm_smul_ofReal_le_one h₃ h₃' hw₃)
      unfold polyEval at this
      exact (le_of_eq (congrArg norm (sum_congr rfl (fun t _ => by ring)))).trans this) hz
  exact (le_of_eq (congrArg norm (sum_congr rfl (fun t _ => by ring)))).trans
    (h.trans (div_one_sub_le hS.nonneg h₂' (norm_smul_ofReal_le h₂ hw₂)))

/-- Derivative in `z₃` at the dilated triple. -/
theorem norm_deriv_thd_le {V₁ V₂ V₃ : E →L[ℂ] E} (hV : VonNeumannTriple V₁ V₂ V₃)
    {r₁ r₂ r₃ : ℝ} (h₁ : 0 ≤ r₁) (h₁' : r₁ ≤ 1) (h₂ : 0 ≤ r₂) (h₂' : r₂ ≤ 1) (h₃ : 0 ≤ r₃)
    (h₃' : r₃ < 1) {B : ℕ} {c : ℕ × ℕ × ℕ → ℂ} {S : ℝ} (hS : SupBound B c S) :
    ‖∑ t ∈ box B, (c t * t.2.2) • (((r₁ : ℂ) • V₁) ^ t.1 * ((r₂ : ℂ) • V₂) ^ t.2.1
      * ((r₃ : ℂ) • V₃) ^ (t.2.2 - 1))‖ ≤ S / (1 - r₃) := by
  have e : ∑ t ∈ box B, (c t * t.2.2) • (((r₁ : ℂ) • V₁) ^ t.1 * ((r₂ : ℂ) • V₂) ^ t.2.1
      * ((r₃ : ℂ) • V₃) ^ (t.2.2 - 1))
      = ∑ t ∈ box B, (c t * t.2.2 * (r₁ : ℂ) ^ t.1 * (r₂ : ℂ) ^ t.2.1 * (r₃ : ℂ) ^ (t.2.2 - 1))
          • (V₁ ^ t.1 * V₂ ^ t.2.1 * V₃ ^ (t.2.2 - 1)) := by
    refine sum_congr rfl (fun t _ => ?_)
    rw [smul_pow, smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm, smul_smul]
    congr 1; ring
  rw [e]
  refine hV (box B) _ (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2 - 1) _
    (fun w₁ w₂ w₃ hw₁ hw₂ hw₃ => ?_)
  have hz : ‖(r₃ : ℂ) * w₃‖ < 1 := (norm_smul_ofReal_le h₃ hw₃).trans_lt h₃'
  have h := norm_sum_deriv_le (box B) (fun t => t.2.2)
    (fun t => c t * ((r₁ : ℂ) * w₁) ^ t.1 * ((r₂ : ℂ) * w₂) ^ t.2.1) (S := S)
    (fun v hv => by
      have := hS _ _ v (norm_smul_ofReal_le_one h₁ h₁' hw₁)
        (norm_smul_ofReal_le_one h₂ h₂' hw₂) hv
      unfold polyEval at this
      exact (le_of_eq (congrArg norm (sum_congr rfl (fun t _ => by ring)))).trans this) hz
  exact (le_of_eq (congrArg norm (sum_congr rfl (fun t _ => by ring)))).trans
    (h.trans (div_one_sub_le hS.nonneg h₃' (norm_smul_ofReal_le h₃ hw₃)))

/-- The `1 - r²` cancellation: `‖H‖ ≤ 1 - r²` and `‖D‖ ≤ S/(1-r)` give `‖H D‖ ≤ 2S`. -/
theorem norm_comp_le_of_cancel {H : E →L[ℂ] F} {D : E →L[ℂ] E} {r S : ℝ} (hr : 0 ≤ r)
    (hr' : r < 1) (hS : 0 ≤ S) (hH : ‖H‖ ≤ 1 - r ^ 2) (hD : ‖D‖ ≤ S / (1 - r)) :
    ‖H ∘L D‖ ≤ 2 * S := by
  have hu : 0 < 1 - r := by linarith
  calc ‖H ∘L D‖ ≤ ‖H‖ * ‖D‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 - r ^ 2) * (S / (1 - r)) :=
        mul_le_mul hH hD (norm_nonneg _) (by nlinarith)
    _ = (1 + r) * S := by field_simp; ring
    _ ≤ 2 * S := by nlinarith

theorem smul_intertwine {V : E →L[ℂ] E} {W : F →L[ℂ] F} {H : E →L[ℂ] F} (h : H ∘L V = W ∘L H)
    (r : ℝ) : H ∘L ((r : ℂ) • V) = ((r : ℂ) • W) ∘L H := by
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, h]

/-- **Foguel–Hankel triples satisfy a degree-independent von Neumann inequality**
(Hartz, Proposition 3.10 for `d = 3`, with the Cauchy estimate in place of Schwarz–Pick).
Let `V₁, V₂, V₃` on `E` and `W₁, W₂, W₃` on `F` satisfy von Neumann's inequality
(`VonNeumannTriple`; Hartz obtains this from Itô's theorem for commuting isometries and
co-isometries), let `H_i V_j = W_j H_i` (the instances used below), `0 ≤ r_j < 1` and
`‖H_j‖ ≤ 1 - r_j²` (by `isBlockContraction_iff` this is contractivity of
`T_j = [[r_j V_j, 0], [H_j, r_j W_j]]`). Then for every polynomial `p` with `|p| ≤ S` on the
closed tridisk and all `x, y`, the vector `p(T)(x, y)` satisfies
`‖p(T)(x,y)‖² ≤ 38 S² (‖x‖² + ‖y‖²)` in the Hilbert-sum norm, independently of the degree. -/
theorem foguel_hankel_polyOp_bound {V₁ V₂ V₃ : E →L[ℂ] E} {W₁ W₂ W₃ : F →L[ℂ] F}
    {H₁ H₂ H₃ : E →L[ℂ] F} (hV : VonNeumannTriple V₁ V₂ V₃) (hW : VonNeumannTriple W₁ W₂ W₃)
    (h₁₁ : H₁ ∘L V₁ = W₁ ∘L H₁) (h₂₂ : H₂ ∘L V₂ = W₂ ∘L H₂) (h₃₃ : H₃ ∘L V₃ = W₃ ∘L H₃)
    (h₂₁ : H₂ ∘L V₁ = W₁ ∘L H₂) (h₃₁ : H₃ ∘L V₁ = W₁ ∘L H₃) (h₃₂ : H₃ ∘L V₂ = W₂ ∘L H₃)
    {r₁ r₂ r₃ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁' : r₁ < 1) (hr₂ : 0 ≤ r₂) (hr₂' : r₂ < 1)
    (hr₃ : 0 ≤ r₃) (hr₃' : r₃ < 1)
    (hH₁ : ‖H₁‖ ≤ 1 - r₁ ^ 2) (hH₂ : ‖H₂‖ ≤ 1 - r₂ ^ 2) (hH₃ : ‖H₃‖ ≤ 1 - r₃ ^ 2)
    {B : ℕ} (c : ℕ × ℕ × ℕ → ℂ) {S : ℝ} (hS : SupBound B c S) (x : E) (y : F) :
    ‖(polyOp B c (blk ((r₁ : ℂ) • V₁) H₁ ((r₁ : ℂ) • W₁)) (blk ((r₂ : ℂ) • V₂) H₂ ((r₂ : ℂ) • W₂))
        (blk ((r₃ : ℂ) • V₃) H₃ ((r₃ : ℂ) • W₃)) (x, y)).1‖ ^ 2
      + ‖(polyOp B c (blk ((r₁ : ℂ) • V₁) H₁ ((r₁ : ℂ) • W₁))
        (blk ((r₂ : ℂ) • V₂) H₂ ((r₂ : ℂ) • W₂))
        (blk ((r₃ : ℂ) • V₃) H₃ ((r₃ : ℂ) • W₃)) (x, y)).2‖ ^ 2
      ≤ 38 * S ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [polyOp_blk (smul_intertwine h₁₁ r₁) (smul_intertwine h₂₂ r₂) (smul_intertwine h₃₃ r₃)
    (smul_intertwine h₂₁ r₁) (smul_intertwine h₃₁ r₁) (smul_intertwine h₃₂ r₂), blk_apply]
  simp only
  have hS0 := hS.nonneg
  set PA := polyOp B c ((r₁ : ℂ) • V₁) ((r₂ : ℂ) • V₂) ((r₃ : ℂ) • V₃)
  set PC := polyOp B c ((r₁ : ℂ) • W₁) ((r₂ : ℂ) • W₂) ((r₃ : ℂ) • W₃)
  have hPA : ‖PA‖ ≤ S :=
    norm_polyOp_smul_le hV hr₁ hr₁'.le hr₂ hr₂'.le hr₃ hr₃'.le hS
  have hPC : ‖PC‖ ≤ S :=
    norm_polyOp_smul_le hW hr₁ hr₁'.le hr₂ hr₂'.le hr₃ hr₃'.le hS
  have hD₁ := norm_comp_le_of_cancel hr₁ hr₁' hS0 hH₁
    (norm_deriv_fst_le hV hr₁ hr₁' hr₂ hr₂'.le hr₃ hr₃'.le hS)
  have hD₂ := norm_comp_le_of_cancel hr₂ hr₂' hS0 hH₂
    (norm_deriv_snd_le hV hr₁ hr₁'.le hr₂ hr₂' hr₃ hr₃'.le hS)
  have hD₃ := norm_comp_le_of_cancel hr₃ hr₃' hS0 hH₃
    (norm_deriv_thd_le hV hr₁ hr₁'.le hr₂ hr₂'.le hr₃ hr₃' hS)
  set Off := H₁ ∘L (∑ t ∈ box B, (c t * t.1) • (((r₁ : ℂ) • V₁) ^ (t.1 - 1)
        * ((r₂ : ℂ) • V₂) ^ t.2.1 * ((r₃ : ℂ) • V₃) ^ t.2.2))
      + H₂ ∘L (∑ t ∈ box B, (c t * t.2.1) • (((r₁ : ℂ) • V₁) ^ t.1
        * ((r₂ : ℂ) • V₂) ^ (t.2.1 - 1) * ((r₃ : ℂ) • V₃) ^ t.2.2))
      + H₃ ∘L (∑ t ∈ box B, (c t * t.2.2) • (((r₁ : ℂ) • V₁) ^ t.1
        * ((r₂ : ℂ) • V₂) ^ t.2.1 * ((r₃ : ℂ) • V₃) ^ (t.2.2 - 1))) with hOff
  have hO : ‖Off‖ ≤ 6 * S := by
    refine (norm_add₃_le).trans ?_
    linarith
  set X := ‖x‖
  set Y := ‖y‖
  have hX : 0 ≤ X := norm_nonneg _
  have hY : 0 ≤ Y := norm_nonneg _
  have ha : ‖PA x‖ ≤ S * X := (PA.le_opNorm x).trans (mul_le_mul_of_nonneg_right hPA hX)
  have hb : ‖Off x + PC y‖ ≤ 6 * S * X + S * Y :=
    (norm_add_le _ _).trans (add_le_add ((Off.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hO hX)) ((PC.le_opNorm y).trans
      (mul_le_mul_of_nonneg_right hPC hY)))
  have ha2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hb2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have key : 38 * S ^ 2 * (X ^ 2 + Y ^ 2) - ((S * X) ^ 2 + (6 * S * X + S * Y) ^ 2)
      = S ^ 2 * ((X - 6 * Y) ^ 2 + Y ^ 2) := by ring
  nlinarith [mul_nonneg (sq_nonneg S) (add_nonneg (sq_nonneg (X - 6 * Y)) (sq_nonneg Y))]

end FoguelBound

section FoguelHankelTriples

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] in
/-- Hartz, Proposition 3.10 (`d = 3`) in its original hypotheses: `V_j` isometries, `W_j`
co-isometries, `T_j = [[r_j V_j, 0], [H_j, r_j W_j]]` contractions (`IsBlockContraction`),
together with von Neumann's inequality for the triples `V` and `W` (explicit hypothesis).
Then `‖p(T)‖ ≤ √38 ‖p‖_∞` for all polynomials, independently of the degree. -/
theorem foguel_hankel_polyOp_bound_of_contraction {V₁ V₂ V₃ : E →L[ℂ] E}
    {W₁ W₂ W₃ : F →L[ℂ] F} {H₁ H₂ H₃ : E →L[ℂ] F}
    (hV : VonNeumannTriple V₁ V₂ V₃) (hW : VonNeumannTriple W₁ W₂ W₃)
    (hVi₁ : ∀ x, ‖V₁ x‖ = ‖x‖) (hVi₂ : ∀ x, ‖V₂ x‖ = ‖x‖) (hVi₃ : ∀ x, ‖V₃ x‖ = ‖x‖)
    (hWc₁ : ∀ y, W₁ (ContinuousLinearMap.adjoint W₁ y) = y)
    (hWc₂ : ∀ y, W₂ (ContinuousLinearMap.adjoint W₂ y) = y)
    (hWc₃ : ∀ y, W₃ (ContinuousLinearMap.adjoint W₃ y) = y)
    (h₁₁ : H₁ ∘L V₁ = W₁ ∘L H₁) (h₂₂ : H₂ ∘L V₂ = W₂ ∘L H₂) (h₃₃ : H₃ ∘L V₃ = W₃ ∘L H₃)
    (h₂₁ : H₂ ∘L V₁ = W₁ ∘L H₂) (h₃₁ : H₃ ∘L V₁ = W₁ ∘L H₃) (h₃₂ : H₃ ∘L V₂ = W₂ ∘L H₃)
    {r₁ r₂ r₃ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁' : r₁ < 1) (hr₂ : 0 ≤ r₂) (hr₂' : r₂ < 1)
    (hr₃ : 0 ≤ r₃) (hr₃' : r₃ < 1)
    (hT₁ : IsBlockContraction r₁ V₁ H₁ W₁) (hT₂ : IsBlockContraction r₂ V₂ H₂ W₂)
    (hT₃ : IsBlockContraction r₃ V₃ H₃ W₃)
    {B : ℕ} (c : ℕ × ℕ × ℕ → ℂ) {S : ℝ} (hS : SupBound B c S) (x : E) (y : F) :
    ‖(polyOp B c (blk ((r₁ : ℂ) • V₁) H₁ ((r₁ : ℂ) • W₁)) (blk ((r₂ : ℂ) • V₂) H₂ ((r₂ : ℂ) • W₂))
        (blk ((r₃ : ℂ) • V₃) H₃ ((r₃ : ℂ) • W₃)) (x, y)).1‖ ^ 2
      + ‖(polyOp B c (blk ((r₁ : ℂ) • V₁) H₁ ((r₁ : ℂ) • W₁))
        (blk ((r₂ : ℂ) • V₂) H₂ ((r₂ : ℂ) • W₂))
        (blk ((r₃ : ℂ) • V₃) H₃ ((r₃ : ℂ) • W₃)) (x, y)).2‖ ^ 2
      ≤ 38 * S ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  foguel_hankel_polyOp_bound hV hW h₁₁ h₂₂ h₃₃ h₂₁ h₃₁ h₃₂ hr₁ hr₁' hr₂ hr₂' hr₃ hr₃'
    (norm_le_of_isBlockContraction hr₁ hr₁' hVi₁ hWc₁ hT₁)
    (norm_le_of_isBlockContraction hr₂ hr₂' hVi₂ hWc₂ hT₂)
    (norm_le_of_isBlockContraction hr₃ hr₃' hVi₃ hWc₃ hT₃) c hS x y

end FoguelHankelTriples

end OperatorTheoryNotes.TridiskInhomogeneousBesovAndFoguel
