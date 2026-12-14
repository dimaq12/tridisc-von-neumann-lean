import Mathlib
import OperatorTheoryNotes.AndoDilationTheorem
import OperatorTheoryNotes.TridiskHilbertBridge

/-!
# Tridisk von Neumann inequality: the open polydisc, and a smaller uniform homogeneous constant

Notation as in `TridiskHomogeneousVonNeumann`: `C(3,n)` is the best constant in
`‖p(T)‖ ≤ C ‖p‖_∞` over homogeneous polynomials `p` of degree `n` in three variables and
commuting contraction triples `T` on a Hilbert space (M. Hartz, *Von Neumann's inequality on the
polydisc*, Math. Ann. 391 (2025), 5235–5264, arXiv:2311.14548).

* `norm_le_closedPolydisk_of_openPolydisk`, `sup_openPolydisk_le_iff_closedPolydisk`: for a
  continuous function on `ℂ^d`, in particular for `MvPolynomial.eval · p`, a bound on the open
  polydisc `𝔻^d` is the same as a bound on the closed polydisc (radial dilation `r z`, `r → 1⁻`).
  `sup_openTridisk_le_iff_closedTridisk` is the case of the coefficient tables `triSum` used in
  the tridisk files, and `norm_triOp_le_of_openTridisk` restates
  `AndoDilationTheorem.norm_triOp_le` with the supremum over the literal open tridisc `𝔻³`.
* `norm_triOp_le_of_cutoffs`: the splitting `p = (1-φ₁)p + φ₁(1-χ₂)p + φ₁χ₂p` of
  `TridiskHomogeneousVonNeumann.norm_triOp_le_of_ando`, with two independent de la Vallée-Poussin
  cut-offs `φ = V(a₁,b₁)` in `z₁` and `χ = V(a₂,b₂)` in `z₂`, multiplier norms `L₁, L₂` and band
  ratios `q₁, q₂, q₃`, giving the constant
  `(1+L₁) K_{q₁} + L₁(1+L₂) K_{q₂} + L₁ L₂ K_{q₃}`, `K_q = ∑_{l<q} (4^{-l} C(2l,l))²`.
* `isMultiplier_dlvp_ratio`: if `s a < b` (`s ≥ 2`), the cut-off `V(a,b)` has multiplier norm
  `≤ (s+1)/(s-1)`.
* `norm_triOp_le_improved`: with `a₁ = a₂ = ⌊n/48⌋`, `b₁ = 21⌊n/48⌋ + 1`, `b₂ = 15⌊n/48⌋ + 1`
  and `(q₁,q₂,q₃) = (48,48,4)`, for **every** degree `n` (no case distinction is needed: for
  `n < 48` the cut-offs degenerate to `a = 0`, `b = 1`),
  `‖p(T)‖ ≤ tridiskConstantImproved · sup_{𝔻̄³} |p|`, where
  `tridiskConstantImproved = (156/35) K₄₈ + (44/35) K₄ ≈ 12.1084 (< 12.1085) < 1211/100 < 25/2`
  (`tridiskConstantImproved_eq` gives the exact rational value).

* `norm_commEval_le_improved_of_isHomogeneous`, `norm_commEval_le_improved_numeric_of_isHomogeneous`:
  the same bound for an element `p` of `MvPolynomial (Fin 3) ℂ` with `p.IsHomogeneous n`, evaluated
  at a commuting triple `T` by `TridiskHilbertBridge.commEval`, under the hypothesis
  `sup_{𝔻³} |p| ≤ S` on the open tridisc: `‖p(T)‖ ≤ tridiskConstantImproved · S ≤ 12.11 · S`.
  The coefficient table is `homCoeff p n`, and `eval_eq_triSum_of_isHomogeneous`,
  `commEval_eq_triOp_of_isHomogeneous` identify `p(z)` and `p(T)` with `triSum` and `triOp`.
* `vonNeumannRatiosHilbert_eq_openPolydisk`, `vonNeumannConstantHilbert_eq_iSup_openPolydisk`: in the
  definition of `TridiskHilbertBridge.vonNeumannConstantHilbert` the normalisation
  `sup_{𝔻̄^d} |p| ≤ 1` may be replaced by `sup_{𝔻^d} |p| ≤ 1`.

The constants `K_q` are evaluated exactly from the recursion
`4^{-(l+1)} C(2l+2,l+1) = 4^{-l} C(2l,l) (2l+1)/(2l+2)` (`cbc_succ`).
Whether `sup ‖p(T)‖/‖p‖_∞ < ∞` over all (inhomogeneous) polynomials remains open.
-/

open Finset Filter Topology

namespace OperatorTheoryNotes.TridiskImprovedConstantAndBridge

open OperatorTheoryNotes.TridiskHomogeneousVonNeumann

/-! ## Open and closed polydisc -/

section Bridge

/-- A continuous function bounded by `M` on the open polydisc `𝔻^d` is bounded by `M` on the
closed polydisc. -/
theorem norm_le_closedPolydisk_of_openPolydisk {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : (Fin d → ℂ) → F} (hf : Continuous f) {M : ℝ}
    (h : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ < 1) → ‖f z‖ ≤ M) :
    ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖f z‖ ≤ M := by
  intro z hz
  have hc : Continuous (fun r : ℝ => f ((r : ℂ) • z)) := hf.comp (by fun_prop)
  have ht : Tendsto (fun r : ℝ => f ((r : ℂ) • z)) (𝓝[<] 1) (𝓝 (f z)) := by
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using this
  refine le_of_tendsto ht.norm ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  apply h
  intro i
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr.1]
  calc r * ‖z i‖ ≤ r * 1 := mul_le_mul_of_nonneg_left (hz i) hr.1.le
    _ < 1 := by linarith [hr.2]

/-- **Open versus closed polydisc for polynomials.** For `p ∈ ℂ[z₁, …, z_d]` and every `M`,
`sup_{𝔻^d} |p| ≤ M` if and only if `sup_{𝔻̄^d} |p| ≤ M`. -/
theorem sup_openPolydisk_le_iff_closedPolydisk {d : ℕ} (p : MvPolynomial (Fin d) ℂ) (M : ℝ) :
    (∀ z : Fin d → ℂ, (∀ i, ‖z i‖ < 1) → ‖MvPolynomial.eval z p‖ ≤ M) ↔
      (∀ z : Fin d → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖MvPolynomial.eval z p‖ ≤ M) :=
  ⟨norm_le_closedPolydisk_of_openPolydisk (MvPolynomial.continuous_eval p),
    fun h z hz => h z (fun i => (hz i).le)⟩

theorem continuous_triSum (c : ℕ → ℕ → ℂ) (n : ℕ) :
    Continuous (fun z : Fin 3 → ℂ => triSum c n (z 0) (z 1) (z 2)) := by
  unfold triSum
  exact continuous_finsetSum _ (fun t _ => by fun_prop)

/-- The open/closed bridge for the coefficient tables `triSum` of the tridisk files. -/
theorem sup_openTridisk_le_iff_closedTridisk (c : ℕ → ℕ → ℂ) (n : ℕ) (S : ℝ) :
    (∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ < 1) → ‖triSum c n (z 0) (z 1) (z 2)‖ ≤ S) ↔
      (∀ w₁ w₂ w₃ : ℂ, ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 → ‖w₃‖ ≤ 1 → ‖triSum c n w₁ w₂ w₃‖ ≤ S) := by
  constructor
  · intro h w₁ w₂ w₃ h₁ h₂ h₃
    have := norm_le_closedPolydisk_of_openPolydisk (continuous_triSum c n) h ![w₁, w₂, w₃]
      (fun i => by fin_cases i <;> simpa)
    simpa using this
  · intro h z hz
    exact h _ _ _ (hz 0).le (hz 1).le (hz 2).le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `AndoDilationTheorem.norm_triOp_le` with the supremum taken over the open tridisc `𝔻³`. -/
theorem norm_triOp_le_of_openTridisk {T₁ T₂ T₃ : E →L[ℂ] E} (h₁ : ‖T₁‖ ≤ 1) (h₂ : ‖T₂‖ ≤ 1)
    (h₃ : ‖T₃‖ ≤ 1) (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃)
    {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℕ → ℂ) (hc : ∀ k₁ k₂, n < k₁ + k₂ → c k₁ k₂ = 0) {S : ℝ}
    (hS : ∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ < 1) → ‖triSum c n (z 0) (z 1) (z 2)‖ ≤ S) :
    ‖triOp c n T₁ T₂ T₃‖ ≤ tridiskConstant * S :=
  AndoDilationTheorem.norm_triOp_le h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hn c hc
    ((sup_openTridisk_le_iff_closedTridisk c n S).1 hS)

end Bridge

/-! ## Two independent cut-offs -/

section Cutoffs

/-- The de la Vallée-Poussin cut-off `V(a,b)` with `s a < b` has multiplier norm at most
`(s+1)/(s-1)`. -/
theorem isMultiplier_dlvp_ratio {a b s : ℕ} (n : ℕ) (hs : 2 ≤ s) (hab : s * a < b) :
    IsMultiplier n (fun k => (dlvpCoeff a b k : ℂ)) (((s : ℝ) + 1) / ((s : ℝ) - 1)) := by
  intro C S hS z hz
  have has : a ≤ s * a := Nat.le_mul_of_pos_left a (by omega)
  have hab' : a < b := lt_of_le_of_lt has hab
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by simp))
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hsab : (s : ℝ) * a ≤ b := by exact_mod_cast hab.le
  have hba : (a : ℝ) < b := by exact_mod_cast hab'
  have hratio : ((b : ℝ) + a) / ((b : ℝ) - a) ≤ ((s : ℝ) + 1) / ((s : ℝ) - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  calc _ ≤ ((b : ℝ) + a) / ((b : ℝ) - a) * S := norm_dlvp_multiplier_le hab' C hS hz
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio hS0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Splitting with two independent cut-offs.** `φ = V(a₁,b₁)` acts on `z₁`, `χ = V(a₂,b₂)` on
`z₂`; `p = (1-φ₁)p + φ₁(1-χ₂)p + φ₁χ₂p`, the three pieces being band-limited in `z₁`, `z₂`, `z₃`
to `[a₁+1,n]`, `[a₂+1,n]`, `[m₃,n]`. -/
theorem norm_triOp_le_of_cutoffs {T₁ T₂ T₃ : E →L[ℂ] E} (h₁ : ‖T₁‖ ≤ 1) (h₂ : ‖T₂‖ ≤ 1)
    (h₃ : ‖T₃‖ ≤ 1) (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃)
    {n : ℕ} (c : ℕ → ℕ → ℂ) (hc : ∀ k₁ k₂, n < k₁ + k₂ → c k₁ k₂ = 0) {S : ℝ}
    (hS : ∀ w₁ w₂ w₃ : ℂ, ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 → ‖w₃‖ ≤ 1 → ‖triSum c n w₁ w₂ w₃‖ ≤ S)
    {a₁ b₁ a₂ b₂ q₁ q₂ q₃ m₃ : ℕ} {L₁ L₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hφ : IsMultiplier n (fun k => (dlvpCoeff a₁ b₁ k : ℂ)) L₁)
    (hχ : IsMultiplier n (fun k => (dlvpCoeff a₂ b₂ k : ℂ)) L₂)
    (hq₁ : n + 1 ≤ q₁ * (a₁ + 1 + 1)) (hq₂ : n + 1 ≤ q₂ * (a₂ + 1 + 1))
    (hm₃ : ∀ k₁ k₂, k₁ < b₁ → k₂ < b₂ → k₁ + k₂ ≤ n → m₃ ≤ n - k₁ - k₂)
    (hq₃ : n + 1 ≤ q₃ * (m₃ + 1)) :
    ‖triOp c n T₁ T₂ T₃‖ ≤
      ((1 + L₁) * ((∑ l ∈ range q₁, cbc l ^ 2 : ℚ) : ℝ)
        + L₁ * (1 + L₂) * ((∑ l ∈ range q₂, cbc l ^ 2 : ℚ) : ℝ)
        + L₁ * L₂ * ((∑ l ∈ range q₃, cbc l ^ 2 : ℚ) : ℝ)) * S := by
  have hA₁₂ := AndoDilationTheorem.andoPair h₁₂ h₁ h₂
  have hA₁₃ := AndoDilationTheorem.andoPair h₁₃ h₁ h₃
  have hA₂₃ := AndoDilationTheorem.andoPair h₂₃ h₂ h₃
  set φ : ℕ → ℂ := fun k => (dlvpCoeff a₁ b₁ k : ℂ) with hφdef
  set χ : ℕ → ℂ := fun k => (dlvpCoeff a₂ b₂ k : ℂ) with hχdef
  have hφ' : IsMultiplier n (fun k => 1 - φ k) (1 + L₁) := isMultiplier_one_sub hφ
  have hχ' : IsMultiplier n (fun k => 1 - χ k) (1 + L₂) := isMultiplier_one_sub hχ
  have hφ1 : ∀ k, k ≤ a₁ → 1 - φ k = 0 := by
    intro k hk; simp [hφdef, dlvpCoeff_eq_one hab₁ hk]
  have hχ1 : ∀ k, k ≤ a₂ → 1 - χ k = 0 := by
    intro k hk; simp [hχdef, dlvpCoeff_eq_one hab₂ hk]
  have hφ0 : ∀ k, b₁ ≤ k → φ k = 0 := by
    intro k hk; simp [hφdef, dlvpCoeff_eq_zero hk hab₁]
  have hχ0 : ∀ k, b₂ ≤ k → χ k = 0 := by
    intro k hk; simp [hχdef, dlvpCoeff_eq_zero hk hab₂]
  set c₁ : ℕ → ℕ → ℂ := fun k₁ k₂ => (1 - φ k₁) * c k₁ k₂ with hc₁
  set d : ℕ → ℕ → ℂ := fun k₁ k₂ => (1 - χ k₂) * c k₁ k₂ with hd
  set c₂ : ℕ → ℕ → ℂ := fun k₁ k₂ => φ k₁ * d k₁ k₂ with hc₂
  set d' : ℕ → ℕ → ℂ := fun k₁ k₂ => χ k₂ * c k₁ k₂ with hd'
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
  have hS₁ := triSum_mult_fst hφ' c hS
  have hSd := triSum_mult_snd hχ' c hS
  have hS₂ := triSum_mult_fst hφ d hSd
  have hSd' := triSum_mult_snd hχ c hS
  have hS₃ := triSum_mult_fst hφ d' hSd'
  have hb₁ : ∀ k₁ k₂, c₁ k₁ k₂ ≠ 0 → a₁ + 1 ≤ k₁ := by
    intro k₁ k₂ h
    by_contra hk
    exact h (by simp only [hc₁]; rw [hφ1 k₁ (by omega), zero_mul])
  have hb₂ : ∀ k₁ k₂, c₂ k₁ k₂ ≠ 0 → a₂ + 1 ≤ k₂ := by
    intro k₁ k₂ h
    by_contra hk
    exact h (by simp only [hc₂, hd]; rw [hχ1 k₂ (by omega), zero_mul, mul_zero])
  have hb₃ : ∀ k₁ k₂, c₃ k₁ k₂ ≠ 0 → m₃ ≤ n - k₁ - k₂ := by
    intro k₁ k₂ h
    have hk₁ : k₁ < b₁ := by
      by_contra hk; exact h (by simp only [hc₃]; rw [hφ0 k₁ (by omega), zero_mul])
    have hk₂ : k₂ < b₂ := by
      by_contra hk; exact h (by simp only [hc₃, hd']; rw [hχ0 k₂ (by omega), zero_mul, mul_zero])
    have hk : k₁ + k₂ ≤ n := by
      by_contra hk
      exact h (by simp only [hc₃, hd']; rw [hc k₁ k₂ (by omega), mul_zero, mul_zero])
    exact hm₃ k₁ k₂ hk₁ hk₂ hk
  have n₁ := norm_triOp_band_fst h₁ h₁₂ h₁₃ hA₂₃ c₁ hb₁ (q := q₁) hq₁ hS₁
  have n₂ := norm_triOp_band_snd h₂ h₁₂ h₂₃ hA₁₃ c₂ hb₂ (q := q₂) hq₂ hS₂
  have n₃ := norm_triOp_band_thd h₃ h₁₃ h₂₃ hA₁₂ c₃ hb₃ (q := q₃) hq₃ hS₃
  rw [hsplit]
  calc ‖triOp c₁ n T₁ T₂ T₃ + triOp c₂ n T₁ T₂ T₃ + triOp c₃ n T₁ T₂ T₃‖
      ≤ ‖triOp c₁ n T₁ T₂ T₃‖ + ‖triOp c₂ n T₁ T₂ T₃‖ + ‖triOp c₃ n T₁ T₂ T₃‖ :=
        norm_add₃_le
    _ ≤ (1 + L₁) * S * ((∑ l ∈ range q₁, cbc l ^ 2 : ℚ) : ℝ)
        + L₁ * ((1 + L₂) * S) * ((∑ l ∈ range q₂, cbc l ^ 2 : ℚ) : ℝ)
        + L₁ * (L₂ * S) * ((∑ l ∈ range q₃, cbc l ^ 2 : ℚ) : ℝ) :=
        add_le_add (add_le_add n₁ n₂) n₃
    _ = _ := by ring

end Cutoffs

/-! ## The constants -/

section Constants

theorem cbc_succ (l : ℕ) : cbc (l + 1) = cbc l * (2 * l + 1) / (2 * l + 2) := by
  unfold cbc
  have h := Nat.succ_mul_centralBinom_succ l
  have h' : ((l : ℚ) + 1) * ((l + 1).centralBinom : ℚ) = 2 * (2 * l + 1) * (l.centralBinom : ℚ) := by
    exact_mod_cast h
  have hl : ((l : ℚ) + 1) ≠ 0 := by positivity
  have e : ((l + 1).centralBinom : ℚ) = 2 * (2 * l + 1) * (l.centralBinom : ℚ) / ((l : ℚ) + 1) := by
    rw [eq_div_iff hl]; linarith
  rw [e, pow_succ]
  field_simp
  ring

theorem sum_sq_cbc_four : ∑ l ∈ range 4, cbc l ^ 2 = (381 : ℚ) / 256 := by
  have h0 : cbc 0 = 1 := by simp [cbc]
  have h1 : cbc 1 = 1 / 2 := by rw [show (1 : ℕ) = 0 + 1 from rfl, cbc_succ, h0]; norm_num
  have h2 : cbc 2 = 3 / 8 := by rw [show (2 : ℕ) = 1 + 1 from rfl, cbc_succ, h1]; norm_num
  have h3 : cbc 3 = 5 / 16 := by rw [show (3 : ℕ) = 2 + 1 from rfl, cbc_succ, h2]; norm_num
  simp only [sum_range_succ, range_zero, sum_empty, h0, h1, h2, h3]
  norm_num

theorem sum_sq_cbc_fortyEight :
    ∑ l ∈ range 48, cbc l ^ 2 = (879983155857059923586964378685116116118361227508993405 / 383123885216472214589586756787577295904684780545900544 : ℚ) := by
  have cbc_zero : cbc 0 = 1 := by simp [cbc]
  have h0 : cbc 0 = 1 := cbc_zero
  have h1 : cbc 1 = 1 / 2 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, cbc_succ, h0]; norm_num
  have h2 : cbc 2 = 3 / 8 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, cbc_succ, h1]; norm_num
  have h3 : cbc 3 = 5 / 16 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, cbc_succ, h2]; norm_num
  have h4 : cbc 4 = 35 / 128 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, cbc_succ, h3]; norm_num
  have h5 : cbc 5 = 63 / 256 := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, cbc_succ, h4]; norm_num
  have h6 : cbc 6 = 231 / 1024 := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, cbc_succ, h5]; norm_num
  have h7 : cbc 7 = 429 / 2048 := by
    rw [show (7 : ℕ) = 6 + 1 from rfl, cbc_succ, h6]; norm_num
  have h8 : cbc 8 = 6435 / 32768 := by
    rw [show (8 : ℕ) = 7 + 1 from rfl, cbc_succ, h7]; norm_num
  have h9 : cbc 9 = 12155 / 65536 := by
    rw [show (9 : ℕ) = 8 + 1 from rfl, cbc_succ, h8]; norm_num
  have h10 : cbc 10 = 46189 / 262144 := by
    rw [show (10 : ℕ) = 9 + 1 from rfl, cbc_succ, h9]; norm_num
  have h11 : cbc 11 = 88179 / 524288 := by
    rw [show (11 : ℕ) = 10 + 1 from rfl, cbc_succ, h10]; norm_num
  have h12 : cbc 12 = 676039 / 4194304 := by
    rw [show (12 : ℕ) = 11 + 1 from rfl, cbc_succ, h11]; norm_num
  have h13 : cbc 13 = 1300075 / 8388608 := by
    rw [show (13 : ℕ) = 12 + 1 from rfl, cbc_succ, h12]; norm_num
  have h14 : cbc 14 = 5014575 / 33554432 := by
    rw [show (14 : ℕ) = 13 + 1 from rfl, cbc_succ, h13]; norm_num
  have h15 : cbc 15 = 9694845 / 67108864 := by
    rw [show (15 : ℕ) = 14 + 1 from rfl, cbc_succ, h14]; norm_num
  have h16 : cbc 16 = 300540195 / 2147483648 := by
    rw [show (16 : ℕ) = 15 + 1 from rfl, cbc_succ, h15]; norm_num
  have h17 : cbc 17 = 583401555 / 4294967296 := by
    rw [show (17 : ℕ) = 16 + 1 from rfl, cbc_succ, h16]; norm_num
  have h18 : cbc 18 = 2268783825 / 17179869184 := by
    rw [show (18 : ℕ) = 17 + 1 from rfl, cbc_succ, h17]; norm_num
  have h19 : cbc 19 = 4418157975 / 34359738368 := by
    rw [show (19 : ℕ) = 18 + 1 from rfl, cbc_succ, h18]; norm_num
  have h20 : cbc 20 = 34461632205 / 274877906944 := by
    rw [show (20 : ℕ) = 19 + 1 from rfl, cbc_succ, h19]; norm_num
  have h21 : cbc 21 = 67282234305 / 549755813888 := by
    rw [show (21 : ℕ) = 20 + 1 from rfl, cbc_succ, h20]; norm_num
  have h22 : cbc 22 = 263012370465 / 2199023255552 := by
    rw [show (22 : ℕ) = 21 + 1 from rfl, cbc_succ, h21]; norm_num
  have h23 : cbc 23 = 514589420475 / 4398046511104 := by
    rw [show (23 : ℕ) = 22 + 1 from rfl, cbc_succ, h22]; norm_num
  have h24 : cbc 24 = 8061900920775 / 70368744177664 := by
    rw [show (24 : ℕ) = 23 + 1 from rfl, cbc_succ, h23]; norm_num
  have h25 : cbc 25 = 15801325804719 / 140737488355328 := by
    rw [show (25 : ℕ) = 24 + 1 from rfl, cbc_succ, h24]; norm_num
  have h26 : cbc 26 = 61989816618513 / 562949953421312 := by
    rw [show (26 : ℕ) = 25 + 1 from rfl, cbc_succ, h25]; norm_num
  have h27 : cbc 27 = 121683714103007 / 1125899906842624 := by
    rw [show (27 : ℕ) = 26 + 1 from rfl, cbc_succ, h26]; norm_num
  have h28 : cbc 28 = 956086325095055 / 9007199254740992 := by
    rw [show (28 : ℕ) = 27 + 1 from rfl, cbc_succ, h27]; norm_num
  have h29 : cbc 29 = 1879204156221315 / 18014398509481984 := by
    rw [show (29 : ℕ) = 28 + 1 from rfl, cbc_succ, h28]; norm_num
  have h30 : cbc 30 = 7391536347803839 / 72057594037927936 := by
    rw [show (30 : ℕ) = 29 + 1 from rfl, cbc_succ, h29]; norm_num
  have h31 : cbc 31 = 14544636039226909 / 144115188075855872 := by
    rw [show (31 : ℕ) = 30 + 1 from rfl, cbc_succ, h30]; norm_num
  have h32 : cbc 32 = 916312070471295267 / 9223372036854775808 := by
    rw [show (32 : ℕ) = 31 + 1 from rfl, cbc_succ, h31]; norm_num
  have h33 : cbc 33 = 1804857108504066435 / 18446744073709551616 := by
    rw [show (33 : ℕ) = 32 + 1 from rfl, cbc_succ, h32]; norm_num
  have h34 : cbc 34 = 7113260368810144185 / 73786976294838206464 := by
    rw [show (34 : ℕ) = 33 + 1 from rfl, cbc_succ, h33]; norm_num
  have h35 : cbc 35 = 14023284727082855679 / 147573952589676412928 := by
    rw [show (35 : ℕ) = 34 + 1 from rfl, cbc_succ, h34]; norm_num
  have h36 : cbc 36 = 110628135069209194801 / 1180591620717411303424 := by
    rw [show (36 : ℕ) = 35 + 1 from rfl, cbc_succ, h35]; norm_num
  have h37 : cbc 37 = 218266320541953276229 / 2361183241434822606848 := by
    rw [show (37 : ℕ) = 36 + 1 from rfl, cbc_succ, h36]; norm_num
  have h38 : cbc 38 = 861577581086657669325 / 9444732965739290427392 := by
    rw [show (38 : ℕ) = 37 + 1 from rfl, cbc_succ, h37]; norm_num
  have h39 : cbc 39 = 1701063429324939500975 / 18889465931478580854784 := by
    rw [show (39 : ℕ) = 38 + 1 from rfl, cbc_succ, h38]; norm_num
  have h40 : cbc 40 = 26876802183334044115405 / 302231454903657293676544 := by
    rw [show (40 : ℕ) = 39 + 1 from rfl, cbc_succ, h39]; norm_num
  have h41 : cbc 41 = 53098072606098965203605 / 604462909807314587353088 := by
    rw [show (41 : ℕ) = 40 + 1 from rfl, cbc_succ, h40]; norm_num
  have h42 : cbc 42 = 209863810776486386280915 / 2417851639229258349412352 := by
    rw [show (42 : ℕ) = 41 + 1 from rfl, cbc_succ, h41]; norm_num
  have h43 : cbc 43 = 414847067813984717066925 / 4835703278458516698824704 := by
    rw [show (43 : ℕ) = 42 + 1 from rfl, cbc_succ, h42]; norm_num
  have h44 : cbc 44 = 3281063172710606398620225 / 38685626227668133590597632 := by
    rw [show (44 : ℕ) = 43 + 1 from rfl, cbc_succ, h43]; norm_num
  have h45 : cbc 45 = 6489213830472088210604445 / 77371252455336267181195264 := by
    rw [show (45 : ℕ) = 44 + 1 from rfl, cbc_succ, h44]; norm_num
  have h46 : cbc 46 = 25674715590128696833261065 / 309485009821345068724781056 := by
    rw [show (46 : ℕ) = 45 + 1 from rfl, cbc_succ, h45]; norm_num
  have h47 : cbc 47 = 50803160635786570329644235 / 618970019642690137449562112 := by
    rw [show (47 : ℕ) = 46 + 1 from rfl, cbc_succ, h46]; norm_num
  simp only [sum_range_succ, range_zero, sum_empty, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47]
  norm_num

/-- The uniform homogeneous tridisk constant obtained from `norm_triOp_le_of_cutoffs` with
`(s₁, s₂) = (21, 15)` and `(q₁, q₂, q₃) = (48, 48, 4)`:
`(1 + 11/10) K₄₈ + (11/10)(1 + 8/7) K₄₈ + (11/10)(8/7) K₄ = (156/35) K₄₈ + (44/35) K₄`. -/
noncomputable def tridiskConstantImproved : ℝ :=
  156 / 35 * ((∑ l ∈ range 48, cbc l ^ 2 : ℚ) : ℝ) + 44 / 35 * ((∑ l ∈ range 4, cbc l ^ 2 : ℚ) : ℝ)

theorem tridiskConstantImproved_eq : tridiskConstantImproved = (5798785731595491812743979048263915039320453354195122397 / 478904856520590268236983445984471619880855975682375680 : ℝ) := by
  unfold tridiskConstantImproved
  rw [sum_sq_cbc_fortyEight, sum_sq_cbc_four]
  push_cast
  norm_num

theorem tridiskConstantImproved_lt : tridiskConstantImproved < 1211 / 100 := by
  rw [tridiskConstantImproved_eq]; norm_num

theorem tridiskConstantImproved_lt_25_div_2 : tridiskConstantImproved < 25 / 2 := by
  have := tridiskConstantImproved_lt; linarith

theorem tridiskConstantImproved_lt_tridiskConstant : tridiskConstantImproved < tridiskConstant := by
  rw [tridiskConstantImproved_eq, tridiskConstant_eq]; norm_num

end Constants

/-! ## The improved uniform bound -/

section Improved

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Homogeneous tridisk inequality with the constant `tridiskConstantImproved ≈ 12.1084`
(`< 12.1085`).**
For commuting contractions `T₁, T₂, T₃` on any complex Hilbert space and every homogeneous
polynomial `p` of any degree `n`, `‖p(T)‖ ≤ tridiskConstantImproved · sup_{𝔻̄³} |p|`. -/
theorem norm_triOp_le_improved {T₁ T₂ T₃ : E →L[ℂ] E} (h₁ : ‖T₁‖ ≤ 1) (h₂ : ‖T₂‖ ≤ 1)
    (h₃ : ‖T₃‖ ≤ 1) (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃)
    {n : ℕ} (c : ℕ → ℕ → ℂ) (hc : ∀ k₁ k₂, n < k₁ + k₂ → c k₁ k₂ = 0) {S : ℝ}
    (hS : ∀ w₁ w₂ w₃ : ℂ, ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 → ‖w₃‖ ≤ 1 → ‖triSum c n w₁ w₂ w₃‖ ≤ S) :
    ‖triOp c n T₁ T₂ T₃‖ ≤ tridiskConstantImproved * S := by
  have hφ := isMultiplier_dlvp_ratio (a := n / 48) (b := 21 * (n / 48) + 1) n
    (s := 21) (by norm_num) (by omega)
  have hχ := isMultiplier_dlvp_ratio (a := n / 48) (b := 15 * (n / 48) + 1) n
    (s := 15) (by norm_num) (by omega)
  have h := norm_triOp_le_of_cutoffs h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ c hc hS (q₁ := 48) (q₂ := 48)
    (q₃ := 4) (m₃ := n - 36 * (n / 48)) (by omega) (by omega) hφ hχ (by omega) (by omega)
    (fun k₁ k₂ hk₁ hk₂ hk => by omega) (by omega)
  convert h using 2
  unfold tridiskConstantImproved
  push_cast
  ring

/-- The same bound with the numerical constant `1211/100 = 12.11`. -/
theorem norm_triOp_le_improved_numeric {T₁ T₂ T₃ : E →L[ℂ] E} (h₁ : ‖T₁‖ ≤ 1) (h₂ : ‖T₂‖ ≤ 1)
    (h₃ : ‖T₃‖ ≤ 1) (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃)
    {n : ℕ} (c : ℕ → ℕ → ℂ) (hc : ∀ k₁ k₂, n < k₁ + k₂ → c k₁ k₂ = 0) {S : ℝ}
    (hS : ∀ w₁ w₂ w₃ : ℂ, ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 → ‖w₃‖ ≤ 1 → ‖triSum c n w₁ w₂ w₃‖ ≤ S) :
    ‖triOp c n T₁ T₂ T₃‖ ≤ 1211 / 100 * S := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 0 0 (by simp) (by simp) (by simp))
  calc ‖triOp c n T₁ T₂ T₃‖ ≤ tridiskConstantImproved * S :=
        norm_triOp_le_improved h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ c hc hS
    _ ≤ 1211 / 100 * S := mul_le_mul_of_nonneg_right tridiskConstantImproved_lt.le hS0

/-- The improved bound with the supremum over the open tridisc `𝔻³`. -/
theorem norm_triOp_le_improved_of_openTridisk {T₁ T₂ T₃ : E →L[ℂ] E} (h₁ : ‖T₁‖ ≤ 1)
    (h₂ : ‖T₂‖ ≤ 1) (h₃ : ‖T₃‖ ≤ 1) (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃)
    (h₂₃ : Commute T₂ T₃) {n : ℕ} (c : ℕ → ℕ → ℂ) (hc : ∀ k₁ k₂, n < k₁ + k₂ → c k₁ k₂ = 0)
    {S : ℝ} (hS : ∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ < 1) → ‖triSum c n (z 0) (z 1) (z 2)‖ ≤ S) :
    ‖triOp c n T₁ T₂ T₃‖ ≤ tridiskConstantImproved * S :=
  norm_triOp_le_improved h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ c hc
    ((sup_openTridisk_le_iff_closedTridisk c n S).1 hS)

end Improved

/-! ## Homogeneous elements of `ℂ[z₁, z₂, z₃]` -/

section Homogeneous

open MvPolynomial TridiskHilbertBridge
open scoped IsMulCommutative

/-- The exponent vector `(k₁, k₂, n - k₁ - k₂)`. -/
noncomputable def triExp (n k₁ k₂ : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![k₁, k₂, n - k₁ - k₂]

theorem triExp_apply (n k₁ k₂ : ℕ) :
    triExp n k₁ k₂ 0 = k₁ ∧ triExp n k₁ k₂ 1 = k₂ ∧ triExp n k₁ k₂ 2 = n - k₁ - k₂ := by
  simp [triExp]

/-- The coefficient table of a form `p` of degree `n`: `c k₁ k₂` is the coefficient of
`z₁^{k₁} z₂^{k₂} z₃^{n-k₁-k₂}` if `k₁ + k₂ ≤ n`, and `0` otherwise. -/
noncomputable def homCoeff (p : MvPolynomial (Fin 3) ℂ) (n k₁ k₂ : ℕ) : ℂ :=
  if k₁ + k₂ ≤ n then p.coeff (triExp n k₁ k₂) else 0

theorem homCoeff_eq_zero (p : MvPolynomial (Fin 3) ℂ) (n : ℕ) :
    ∀ k₁ k₂, n < k₁ + k₂ → homCoeff p n k₁ k₂ = 0 := by
  intro k₁ k₂ h
  simp [homCoeff, show ¬ (k₁ + k₂ ≤ n) by omega]

/-- A form of degree `n` in three variables, evaluated at a point of any commutative
`ℂ`-algebra, is the sum over its coefficient table `homCoeff p n`. -/
theorem aeval_eq_sum_of_isHomogeneous {R : Type*} [CommSemiring R] [Algebra ℂ R] (x : Fin 3 → R)
    {p : MvPolynomial (Fin 3) ℂ} {n : ℕ} (hp : p.IsHomogeneous n) :
    aeval x p = ∑ t ∈ range (n + 1) ×ˢ range (n + 1),
      homCoeff p n t.1 t.2 • (x 0 ^ t.1 * x 1 ^ t.2 * x 2 ^ (n - t.1 - t.2)) := by
  classical
  set D := (range (n + 1) ×ˢ range (n + 1)).filter (fun t : ℕ × ℕ => t.1 + t.2 ≤ n) with hD
  have hinj : Set.InjOn (fun t : ℕ × ℕ => triExp n t.1 t.2) D := by
    intro a _ b _ hab
    have h0 := congrArg (fun m : Fin 3 →₀ ℕ => m 0) hab
    have h1 := congrArg (fun m : Fin 3 →₀ ℕ => m 1) hab
    simp only [(triExp_apply _ _ _).1, (triExp_apply _ _ _).2.1] at h0 h1
    exact Prod.ext h0 h1
  have hR : ∑ t ∈ range (n + 1) ×ˢ range (n + 1),
      homCoeff p n t.1 t.2 • (x 0 ^ t.1 * x 1 ^ t.2 * x 2 ^ (n - t.1 - t.2))
      = ∑ t ∈ D, aeval x (monomial (triExp n t.1 t.2) (p.coeff (triExp n t.1 t.2))) := by
    rw [hD, sum_filter]
    refine sum_congr rfl (fun t _ => ?_)
    split_ifs with h
    · rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_three,
        (triExp_apply _ _ _).1, (triExp_apply _ _ _).2.1, (triExp_apply _ _ _).2.2,
        Algebra.smul_def]
      simp only [homCoeff, h, ↓reduceIte]
    · simp only [homCoeff, h, ↓reduceIte, zero_smul]
  rw [hR, ← sum_image (g := fun t : ℕ × ℕ => triExp n t.1 t.2)
    (f := fun m => aeval x (monomial m (p.coeff m))) hinj]
  conv_lhs => rw [p.as_sum, map_sum]
  refine sum_subset ?_ ?_
  · intro m hm
    have hsum : m 0 + m 1 + m 2 = n := by
      have := hp (mem_support_iff.1 hm)
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at this
    rw [mem_image]
    refine ⟨(m 0, m 1), ?_, ?_⟩
    · simp only [hD, mem_filter, mem_product, mem_range]; omega
    · ext i
      fin_cases i <;> simp [triExp]
      omega
  · intro m _ hm
    rw [notMem_support_iff.1 hm, monomial_zero, map_zero]

/-- For a form `p` of degree `n`, `p(z) = triSum (homCoeff p n) n z₁ z₂ z₃`. -/
theorem eval_eq_triSum_of_isHomogeneous {p : MvPolynomial (Fin 3) ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) (z : Fin 3 → ℂ) :
    eval z p = triSum (homCoeff p n) n (z 0) (z 1) (z 2) := by
  have h := aeval_eq_sum_of_isHomogeneous z hp
  rw [show eval z p = aeval z p from rfl, h, triSum]
  refine sum_congr rfl (fun t _ => ?_)
  rw [smul_eq_mul]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- For a form `p` of degree `n` and a commuting triple `T`,
`commEval T p = triOp (homCoeff p n) n T₁ T₂ T₃`. -/
theorem commEval_eq_triOp_of_isHomogeneous {T : Fin 3 → E →L[ℂ] E}
    (hT : ∀ i j, Commute (T i) (T j)) {p : MvPolynomial (Fin 3) ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) :
    commEval T p = triOp (homCoeff p n) n (T 0) (T 1) (T 2) := by
  have : IsMulCommutative (Algebra.adjoin ℂ (Set.range T)) :=
    Algebra.isMulCommutative_adjoin ℂ (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hT i j)
  rw [commEval_eq hT, commEvalHom, AlgHom.comp_apply, aeval_eq_sum_of_isHomogeneous _ hp,
    map_sum, triOp]
  refine sum_congr rfl (fun t _ => ?_)
  simp only [Subalgebra.coe_val, Subalgebra.coe_smul, Subalgebra.coe_mul, Subalgebra.coe_pow]

/-- **The improved bound for elements of `ℂ[z₁, z₂, z₃]`.** For commuting contractions
`T₀, T₁, T₂` on a complex Hilbert space and a form `p` of degree `n` with `|p| ≤ S` on the open
tridisc `𝔻³`, `‖p(T)‖ ≤ tridiskConstantImproved · S`. -/
theorem norm_commEval_le_improved_of_isHomogeneous {T : Fin 3 → E →L[ℂ] E}
    (hT1 : ∀ i, ‖T i‖ ≤ 1) (hT : ∀ i j, Commute (T i) (T j)) {p : MvPolynomial (Fin 3) ℂ}
    {n : ℕ} (hp : p.IsHomogeneous n) {S : ℝ}
    (hS : ∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ < 1) → ‖eval z p‖ ≤ S) :
    ‖commEval T p‖ ≤ tridiskConstantImproved * S := by
  have hS' := (sup_openPolydisk_le_iff_closedPolydisk p S).1 hS
  rw [commEval_eq_triOp_of_isHomogeneous hT hp]
  refine norm_triOp_le_improved (hT1 0) (hT1 1) (hT1 2) (hT 0 1) (hT 0 2) (hT 1 2)
    (homCoeff p n) (homCoeff_eq_zero p n) (fun w₁ w₂ w₃ h₁ h₂ h₃ => ?_)
  have := hS' ![w₁, w₂, w₃] (fun i => by fin_cases i <;> simpa)
  rw [eval_eq_triSum_of_isHomogeneous hp] at this
  simpa using this

/-- The same bound with the numerical constant `1211/100 = 12.11`. -/
theorem norm_commEval_le_improved_numeric_of_isHomogeneous {T : Fin 3 → E →L[ℂ] E}
    (hT1 : ∀ i, ‖T i‖ ≤ 1) (hT : ∀ i j, Commute (T i) (T j)) {p : MvPolynomial (Fin 3) ℂ}
    {n : ℕ} (hp : p.IsHomogeneous n) {S : ℝ}
    (hS : ∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ < 1) → ‖eval z p‖ ≤ S) :
    ‖commEval T p‖ ≤ 1211 / 100 * S := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (fun i => by simp))
  exact (norm_commEval_le_improved_of_isHomogeneous hT1 hT hp hS).trans
    (mul_le_mul_of_nonneg_right tridiskConstantImproved_lt.le hS0)

end Homogeneous

/-! ## The Hilbert-space constant with the open polydisc -/

section HilbertOpen

open MvPolynomial TridiskHilbertBridge

/-- The ratio set `TridiskHilbertBridge.vonNeumannRatiosHilbert d`, normalised by
`sup_{𝔻̄^d} |p| ≤ 1`, coincides with the set normalised by `sup_{𝔻^d} |p| ≤ 1`. -/
theorem vonNeumannRatiosHilbert_eq_openPolydisk (d : ℕ) :
    vonNeumannRatiosHilbert d =
      {r | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
          (_ : CompleteSpace H) (T : Fin d → H →L[ℂ] H) (p : MvPolynomial (Fin d) ℂ),
          (∀ i j, Commute (T i) (T j)) ∧ (∀ i, ‖T i‖ < 1) ∧
          (∀ z : Fin d → ℂ, (∀ i, ‖z i‖ < 1) → ‖eval z p‖ ≤ 1) ∧ r = ‖commEval T p‖} := by
  ext r
  constructor
  · rintro ⟨H, i₁, i₂, i₃, T, p, hc, hT, hp, rfl⟩
    exact ⟨H, i₁, i₂, i₃, T, p, hc, hT, fun z hz => hp z fun i => (hz i).le, rfl⟩
  · rintro ⟨H, i₁, i₂, i₃, T, p, hc, hT, hp, rfl⟩
    exact ⟨H, i₁, i₂, i₃, T, p, hc, hT, (sup_openPolydisk_le_iff_closedPolydisk p 1).1 hp, rfl⟩

/-- `vonNeumannConstantHilbert d` as the supremum over polynomials with `sup_{𝔻^d} |p| ≤ 1`. -/
theorem vonNeumannConstantHilbert_eq_iSup_openPolydisk (d : ℕ) :
    vonNeumannConstantHilbert d =
      ⨆ r : {r | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
          (_ : CompleteSpace H) (T : Fin d → H →L[ℂ] H) (p : MvPolynomial (Fin d) ℂ),
          (∀ i j, Commute (T i) (T j)) ∧ (∀ i, ‖T i‖ < 1) ∧
          (∀ z : Fin d → ℂ, (∀ i, ‖z i‖ < 1) → ‖eval z p‖ ≤ 1) ∧ r = ‖commEval T p‖},
        ENNReal.ofReal (r : ℝ) := by
  rw [← vonNeumannRatiosHilbert_eq_openPolydisk]
  rfl

end HilbertOpen

end OperatorTheoryNotes.TridiskImprovedConstantAndBridge
