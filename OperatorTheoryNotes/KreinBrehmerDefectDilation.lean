import Mathlib
import OperatorTheoryNotes.TridiskHomogeneousVonNeumann

/-!
# Brehmer defect, inclusion–exclusion reproducing identity and an indefinite defect bound

For a commuting `d`-tuple `T = (T_0, …, T_{d-1})` of bounded operators on a complex Hilbert
space, `T^α = ∏ T_i^{α_i}` and the Brehmer defect is
`Δ_T = ∑_{J ⊆ [d]} (-1)^{|J|} (T^{1_J})^* T^{1_J}`.

Main results (all `d ≥ 1`, all polynomials, no degree restriction):

* `sum_box_telescope`, `boxSum_brehmerDefect`: on every box,
  `∑_{α ∈ [0,M)^d} (T^α)^* Δ_T T^α = ∑_{J} (-1)^{|J|} (T^{M 1_J})^* T^{M 1_J}`
  (product of one-variable telescoping sums, proved in `ℂ[z_0, …, z_{d-1}]`).
* `tendsto_boxSum_brehmerDefect` (`‖T_i‖ < 1`) and
  `boxSum_brehmerDefect_eq_one_of_nilpotent` (`T_i^M = 0`): the reproducing identity
  `∑_{α ∈ ℕ^d} (T^α)^* Δ_T T^α = I`.
* `norm_toeplitz_le`: if `|p| ≤ S` on the torus, then
  `|∑_{α ∈ B} ∑_β p_β ⟪v_α, u_{α+β}⟫| ≤ S ‖v‖₂ ‖u‖₂` (exact averaging over the grid `μ_N^d`;
  this is the norm bound for analytic Toeplitz operators on `ℓ²(ℕ^d; K)`).
* `norm_opEval_le_of_defect_split`: if the reproducing identity holds and
  `Δ_T = D₊^* D₊ - D₋^* D₋`, then `‖p(T)‖ ≤ (1 + 2q) sup_{𝕋^d} |p|`, where `q` bounds
  `‖∑_α (T^α)^* D₋^* D₋ T^α‖`. Proof: `⟪y, p(T) x⟫ = ∑_α ⟪T^α y, Δ_T T^α p(T) x⟫` splits into two
  Toeplitz forms, and `∑_α (T^α)^* D₊^* D₊ T^α = I + ∑_α (T^α)^* D₋^* D₋ T^α`.
  `norm_opEval_le_of_defect_split_of_nilpotent` is the finite (nilpotent) form.
* `norm_opEval_le_of_brehmerDefect_nonneg`: Brehmer's theorem for pure tuples
  (`Δ_T ≥ 0` and the reproducing identity give `‖p(T)‖ ≤ sup |p|`); for pure tuples the
  sub-tuple conditions `Δ_{T_J} ≥ 0` are not needed as hypotheses.
  `brehmerDefect_nonneg_not_sufficient`: without purity `Δ_T ≥ 0` alone does not suffice
  (`T = (I, 2I)` on `ℂ` has `Δ_T = 0`).
* `brehmerDefect_pair_nonneg`, `andoPair_of_doubly_commuting`: doubly commuting contractions
  satisfy `Δ = (I - A^*A)(I - B^*B) ≥ 0`, hence Andô's inequality in the form of the hypothesis
  `TridiskHomogeneousVonNeumann.AndoPair` (via `(rA, rB)`, `r → 1⁻`).

The positive case is classical (Brehmer 1961; for pure tuples see also Curto–Vasilescu 1993).
The indefinite bound is an elementary consequence of the same factorisation. Andô's theorem for
general (not doubly commuting) pairs is not proved here.
-/

open Finset MvPolynomial Filter Topology ComplexConjugate
open scoped InnerProductSpace IsMulCommutative

namespace OperatorTheoryNotes.KreinBrehmerDefectDilation

/-! ## Multi-index boxes and the inclusion–exclusion telescoping identity -/

section Combinatorics

variable {d : ℕ}

/-- The box `{α : ∀ i, α i < M}` of multi-indices in `ℕ^d`. -/
noncomputable def box (d M : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin d => range M).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem mem_box {M : ℕ} {α : Fin d →₀ ℕ} : α ∈ box d M ↔ ∀ i, α i < M := by
  simp only [box, Finset.mem_map, Fintype.mem_piFinset, mem_range, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    simpa using hf i
  · intro h
    exact ⟨α, h, by simp⟩

theorem box_mono {M N : ℕ} (h : M ≤ N) : box d M ⊆ box d N := fun _ hα =>
  mem_box.2 fun i => (mem_box.1 hα i).trans_le h

/-- The multi-index `M · 1_J`. -/
noncomputable def cube (J : Finset (Fin d)) (M : ℕ) : Fin d →₀ ℕ :=
  ∑ i ∈ J, Finsupp.single i M

theorem cube_apply (J : Finset (Fin d)) (M : ℕ) (i : Fin d) :
    cube J M i = if i ∈ J then M else 0 := by
  classical
  simp [cube, Finsupp.single_apply]

theorem cube_empty (M : ℕ) : cube (∅ : Finset (Fin d)) M = 0 := by simp [cube]

theorem monomial_cube (J : Finset (Fin d)) (M : ℕ) :
    (monomial (cube J M) 1 : MvPolynomial (Fin d) ℂ) = ∏ i ∈ J, X i ^ M := by
  rw [cube, monomial_sum_one]
  exact prod_congr rfl fun i _ => X_pow_eq_monomial.symm

theorem sum_box_monomial (M : ℕ) :
    ∑ α ∈ box d M, (monomial α 1 : MvPolynomial (Fin d) ℂ)
      = ∏ i : Fin d, ∑ k ∈ range M, X i ^ k := by
  rw [prod_univ_sum, box, sum_map]
  refine sum_congr rfl fun f _ => ?_
  rw [Equiv.coe_toEmbedding, monomial_eq, C_1, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp

theorem prod_one_sub_X_pow (M : ℕ) :
    ∏ i : Fin d, (1 - X i ^ M : MvPolynomial (Fin d) ℂ)
      = ∑ J ∈ univ.powerset, (-1 : ℂ) ^ J.card • monomial (cube J M) 1 := by
  have h : ∀ i : Fin d, (1 - X i ^ M : MvPolynomial (Fin d) ℂ) = -X i ^ M + 1 :=
    fun i => by ring
  simp_rw [h, prod_add, prod_const_one, mul_one, prod_neg, monomial_cube]
  refine sum_congr rfl fun J _ => ?_
  rw [smul_eq_C_mul, map_pow, map_neg, map_one]

/-- Polynomial form of the telescoping identity:
`(∑_{α < M} z^α) ∏_i (1 - z_i) = ∏_i (1 - z_i^M)`. -/
theorem box_mul_defect_poly (M : ℕ) :
    ∑ α ∈ box d M, ∑ J ∈ univ.powerset,
        (-1 : ℂ) ^ J.card • (monomial (α + cube J 1) 1 : MvPolynomial (Fin d) ℂ)
      = ∑ J ∈ univ.powerset, (-1 : ℂ) ^ J.card • monomial (cube J M) 1 := by
  have h1 := prod_one_sub_X_pow (d := d) 1
  simp only [pow_one] at h1
  rw [← prod_one_sub_X_pow, ← prod_congr rfl (fun i _ => geom_sum_mul_neg (X i) M),
    prod_mul_distrib, ← sum_box_monomial, h1, sum_mul]
  refine sum_congr rfl fun α _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [mul_smul_comm, monomial_mul_monomial, one_mul]

/-- **Inclusion–exclusion telescoping on a box.** For any function `g` on multi-indices,
`∑_{α ∈ [0,M)^d} ∑_{J ⊆ [d]} (-1)^{|J|} g(α + 1_J) = ∑_{J ⊆ [d]} (-1)^{|J|} g(M · 1_J)`. -/
theorem sum_box_telescope {G : Type*} [AddCommGroup G] [Module ℂ G]
    (g : (Fin d →₀ ℕ) → G) (M : ℕ) :
    ∑ α ∈ box d M, ∑ J ∈ univ.powerset, (-1 : ℂ) ^ J.card • g (α + cube J 1)
      = ∑ J ∈ univ.powerset, (-1 : ℂ) ^ J.card • g (cube J M) := by
  classical
  let Φ : MvPolynomial (Fin d) ℂ →ₗ[ℂ] G :=
    { toFun := fun q => ∑ γ ∈ box d (M + 1), q.coeff γ • g γ
      map_add' := fun q r => by simp [add_smul, sum_add_distrib]
      map_smul' := fun c q => by simp [smul_sum, mul_smul] }
  have hmono : ∀ γ ∈ box d (M + 1), Φ (monomial γ 1) = g γ := by
    intro γ hγ
    simp [Φ, coeff_monomial, hγ]
  have h := congrArg Φ (box_mul_defect_poly (d := d) M)
  simp only [map_sum, map_smul] at h
  calc _ = ∑ α ∈ box d M, ∑ J ∈ univ.powerset,
        (-1 : ℂ) ^ J.card • Φ (monomial (α + cube J 1) 1) := by
          refine sum_congr rfl fun α hα => sum_congr rfl fun J _ => ?_
          rw [hmono]
          rw [mem_box] at hα ⊢
          intro i
          have := hα i
          rw [Finsupp.add_apply, cube_apply]
          split_ifs <;> omega
    _ = ∑ J ∈ univ.powerset, (-1 : ℂ) ^ J.card • Φ (monomial (cube J M) 1) := h
    _ = _ := by
          refine sum_congr rfl fun J _ => ?_
          rw [hmono]
          rw [mem_box]
          intro i
          rw [cube_apply]
          split_ifs <;> omega

end Combinatorics

/-! ## A discrete Fourier bound for vector-valued analytic Toeplitz forms on `ℕ^d` -/

section Toeplitz

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

/-- The character `γ ↦ ζ^γ` at the grid point `ζ = (ω^{j_0}, …, ω^{j_{d-1}})`. -/
noncomputable def chi (ω : ℂ) {N : ℕ} (j : Fin d → Fin N) (γ : Fin d →₀ ℕ) : ℂ :=
  ∏ i, (ω ^ (j i : ℕ)) ^ γ i

theorem chi_add (ω : ℂ) {N : ℕ} (j : Fin d → Fin N) (α β : Fin d →₀ ℕ) :
    chi ω j (α + β) = chi ω j α * chi ω j β := by
  simp only [chi, Finsupp.add_apply, pow_add, prod_mul_distrib]

/-- Orthogonality of the characters on the grid `μ_N^d`. -/
theorem sum_chi_mul_conj {ω : ℂ} {N : ℕ} (hω : IsPrimitiveRoot ω N) (hN : 0 < N)
    {a b : Fin d →₀ ℕ} (ha : ∀ i, a i < N) (hb : ∀ i, b i < N) :
    ∑ j : Fin d → Fin N, chi ω j a * conj (chi ω j b) = if a = b then (N : ℂ) ^ d else 0 := by
  have hstar : conj ω = ω⁻¹ :=
    TridiskHomogeneousVonNeumann.star_eq_inv_of_primitive hω hN.ne'
  have h1 : ∀ j : Fin d → Fin N, chi ω j a * conj (chi ω j b)
      = ∏ i, (ω ^ a i * ω⁻¹ ^ b i) ^ (j i : ℕ) := by
    intro j
    simp only [chi, map_prod, map_pow, hstar, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (a i), mul_comm (b i)]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (i : Fin d) (k : Fin N) => (ω ^ a i * ω⁻¹ ^ b i) ^ (k : ℕ))]
  have h2 : ∀ i, ∑ k : Fin N, (ω ^ a i * ω⁻¹ ^ b i) ^ (k : ℕ)
      = if a i = b i then (N : ℂ) else 0 := by
    intro i
    rw [Fin.sum_univ_eq_sum_range (fun k => (ω ^ a i * ω⁻¹ ^ b i) ^ k) N]
    exact TridiskHomogeneousVonNeumann.sum_pow_mul_inv_pow hω (ha i) (hb i)
  simp_rw [h2]
  rw [Fintype.prod_ite_zero]
  simp [DFunLike.ext_iff, Finset.prod_const, Finset.card_univ]

/-- Exact grid-averaging identity behind the Toeplitz bound. -/
theorem sum_inner_grid {ω : ℂ} {N : ℕ} (hω : IsPrimitiveRoot ω N) (hN : 0 < N)
    (p : MvPolynomial (Fin d) ℂ) (B B' : Finset (Fin d →₀ ℕ))
    (hBB : ∀ α ∈ B, ∀ β ∈ p.support, α + β ∈ B') (hB' : ∀ γ ∈ B', ∀ i, γ i < N)
    (v u : (Fin d →₀ ℕ) → K) :
    ∑ j : Fin d → Fin N, ⟪∑ α ∈ B, conj (chi ω j α) • v α,
        eval (fun i => ω ^ (j i : ℕ)) p • ∑ γ ∈ B', conj (chi ω j γ) • u γ⟫_ℂ
      = (N : ℂ) ^ d * ∑ α ∈ B, ∑ β ∈ p.support, p.coeff β * ⟪v α, u (α + β)⟫_ℂ := by
  have hev : ∀ j : Fin d → Fin N, eval (fun i => ω ^ (j i : ℕ)) p
      = ∑ β ∈ p.support, p.coeff β * chi ω j β := fun j => by
    rw [eval_eq']; rfl
  have lhs : ∀ j : Fin d → Fin N, ⟪∑ α ∈ B, conj (chi ω j α) • v α,
        eval (fun i => ω ^ (j i : ℕ)) p • ∑ γ ∈ B', conj (chi ω j γ) • u γ⟫_ℂ
      = ∑ α ∈ B, ∑ β ∈ p.support, ∑ γ ∈ B',
          (chi ω j (α + β) * conj (chi ω j γ)) * (p.coeff β * ⟪v α, u γ⟫_ℂ) := by
    intro j
    rw [hev, sum_inner]
    refine sum_congr rfl fun α _ => ?_
    rw [inner_smul_left, Complex.conj_conj, inner_smul_right, inner_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun β _ => ?_
    simp only [mul_sum]
    refine sum_congr rfl fun γ _ => ?_
    rw [inner_smul_right, chi_add]
    ring
  simp_rw [lhs]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun α hα => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun β hβ => ?_
  rw [sum_comm]
  have hαβ := hBB α hα β hβ
  calc _ = ∑ γ ∈ B', (if α + β = γ then (N : ℂ) ^ d else 0) * (p.coeff β * ⟪v α, u γ⟫_ℂ) := by
        refine sum_congr rfl fun γ hγ => ?_
        rw [← sum_mul, sum_chi_mul_conj hω hN (hB' _ hαβ) (hB' _ hγ)]
    _ = _ := by
        simp only [ite_mul, zero_mul, sum_ite_eq, hαβ, ite_true]

/-- **Discrete Fourier bound for analytic Toeplitz forms.** If `|p| ≤ S` on the torus
`𝕋^d`, then for vector sequences `u, v` on `ℕ^d`,
`|∑_{α ∈ B} ∑_β p_β ⟪v_α, u_{α+β}⟫| ≤ S ‖v|_B‖₂ ‖u|_{B'}‖₂` whenever `B + supp p ⊆ B'`. -/
theorem norm_toeplitz_le (p : MvPolynomial (Fin d) ℂ) {S : ℝ}
    (hS : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) → ‖eval z p‖ ≤ S)
    (B B' : Finset (Fin d →₀ ℕ)) (hBB : ∀ α ∈ B, ∀ β ∈ p.support, α + β ∈ B')
    (v u : (Fin d →₀ ℕ) → K) :
    ‖∑ α ∈ B, ∑ β ∈ p.support, p.coeff β * ⟪v α, u (α + β)⟫_ℂ‖
      ≤ S * √(∑ α ∈ B, ‖v α‖ ^ 2) * √(∑ γ ∈ B', ‖u γ‖ ^ 2) := by
  classical
  set N : ℕ := 1 + ∑ γ ∈ B ∪ B', ∑ i, γ i with hNdef
  have hN : 0 < N := by omega
  have hlt : ∀ γ ∈ B ∪ B', ∀ i, γ i < N := fun γ hγ i => by
    have h1 : γ i ≤ ∑ i, γ i :=
      single_le_sum (f := fun i => γ i) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h2 : ∑ i, γ i ≤ ∑ γ ∈ B ∪ B', ∑ i, γ i :=
      single_le_sum (f := fun γ : Fin d →₀ ℕ => ∑ i, γ i) (fun _ _ => Nat.zero_le _) hγ
    omega
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hω : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one hN.ne'
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS (fun _ => 1) (fun _ => by simp))
  set F : (Fin d → Fin N) → K := fun j => ∑ α ∈ B, conj (chi ω j α) • v α
  set G : (Fin d → Fin N) → K := fun j => ∑ γ ∈ B', conj (chi ω j γ) • u γ
  have key := sum_inner_grid hω hN p B B' hBB (fun γ hγ => hlt γ (mem_union_right _ hγ)) v u
  have pars : ∀ (C : Finset (Fin d →₀ ℕ)), (∀ γ ∈ C, ∀ i, γ i < N) → ∀ w : (Fin d →₀ ℕ) → K,
      ∑ j : Fin d → Fin N, ‖∑ α ∈ C, conj (chi ω j α) • w α‖ ^ 2
        = (N : ℝ) ^ d * ∑ α ∈ C, ‖w α‖ ^ 2 := by
    intro C hC w
    have h := sum_inner_grid hω hN 1 C C (by simp) hC w w
    simp only [map_one, one_smul, support_one, sum_singleton, add_zero] at h
    simp only [← TridiskHomogeneousVonNeumann.ofReal_norm_sq_eq_inner] at h
    have h1 : (1 : MvPolynomial (Fin d) ℂ).coeff 0 = 1 := by simp
    simp only [h1, one_mul] at h
    exact_mod_cast h
  have parF := pars B (fun γ hγ => hlt γ (mem_union_left _ hγ)) v
  have parG := pars B' (fun γ hγ => hlt γ (mem_union_right _ hγ)) u
  have hP : ∀ j : Fin d → Fin N, ‖eval (fun i => ω ^ (j i : ℕ)) p‖ ≤ S := fun j =>
    hS _ (fun i => by rw [norm_pow, hω1, one_pow])
  have hNd : (0 : ℝ) < (N : ℝ) ^ d := by positivity
  set X := ∑ α ∈ B, ∑ β ∈ p.support, p.coeff β * ⟪v α, u (α + β)⟫_ℂ
  have hmain : (N : ℝ) ^ d * ‖X‖
      ≤ (N : ℝ) ^ d * (S * √(∑ α ∈ B, ‖v α‖ ^ 2) * √(∑ γ ∈ B', ‖u γ‖ ^ 2)) := by
    calc (N : ℝ) ^ d * ‖X‖ = ‖(N : ℂ) ^ d * X‖ := by
          rw [norm_mul, norm_pow, Complex.norm_natCast]
      _ = ‖∑ j : Fin d → Fin N, ⟪F j, eval (fun i => ω ^ (j i : ℕ)) p • G j⟫_ℂ‖ := by
          rw [key]
      _ ≤ ∑ j : Fin d → Fin N, ‖F j‖ * (S * ‖G j‖) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
          refine (norm_inner_le_norm _ _).trans ?_
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hP j) (norm_nonneg _)) (norm_nonneg _)
      _ = S * ∑ j : Fin d → Fin N, ‖F j‖ * ‖G j‖ := by
          rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; ring
      _ ≤ S * (√(∑ j : Fin d → Fin N, ‖F j‖ ^ 2) * √(∑ j : Fin d → Fin N, ‖G j‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hS0
      _ = (N : ℝ) ^ d * (S * √(∑ α ∈ B, ‖v α‖ ^ 2) * √(∑ γ ∈ B', ‖u γ‖ ^ 2)) := by
          simp only [F, G]
          rw [parF, parG, Real.sqrt_mul hNd.le, Real.sqrt_mul hNd.le]
          have : √((N : ℝ) ^ d) * √((N : ℝ) ^ d) = (N : ℝ) ^ d := Real.mul_self_sqrt hNd.le
          linear_combination (S * √(∑ α ∈ B, ‖v α‖ ^ 2) * √(∑ γ ∈ B', ‖u γ‖ ^ 2)) * this
  exact le_of_mul_le_mul_left hmain hNd

end Toeplitz

/-! ## Commuting tuples, monomials and the Brehmer defect -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {d : ℕ}

/-- Pairwise commuting `d`-tuple of bounded operators. -/
def PairwiseCommute (T : Fin d → E →L[ℂ] E) : Prop := ∀ i j, Commute (T i) (T j)

/-- The evaluation homomorphism `p ↦ p(T)` of a commuting tuple, valued in the commutative
subalgebra generated by `T`. -/
noncomputable def opEvalHom {T : Fin d → E →L[ℂ] E} (h : PairwiseCommute T) :
    MvPolynomial (Fin d) ℂ →ₐ[ℂ] (E →L[ℂ] E) :=
  haveI : IsMulCommutative (Algebra.adjoin ℂ (Set.range T)) :=
    Algebra.isMulCommutative_adjoin ℂ (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact h i j)
  (Algebra.adjoin ℂ (Set.range T)).val.comp
    (MvPolynomial.aeval fun i => (⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
      Algebra.adjoin ℂ (Set.range T)))

/-- `p(T)` for a commuting tuple (and `0` for a non-commuting family). -/
noncomputable def opEval (T : Fin d → E →L[ℂ] E) (p : MvPolynomial (Fin d) ℂ) : E →L[ℂ] E := by
  classical
  exact if h : PairwiseCommute T then opEvalHom h p else 0

/-- The monomial `T^α = ∏_i T_i^{α_i}`. -/
noncomputable def mpow (T : Fin d → E →L[ℂ] E) (α : Fin d →₀ ℕ) : E →L[ℂ] E :=
  opEval T (monomial α 1)

variable {T : Fin d → E →L[ℂ] E}

theorem opEval_eq (h : PairwiseCommute T) (p : MvPolynomial (Fin d) ℂ) :
    opEval T p = opEvalHom h p := by
  simp [opEval, h]

theorem opEvalHom_X (h : PairwiseCommute T) (i : Fin d) : opEvalHom h (X i) = T i := by
  simp [opEvalHom]

theorem mpow_add (h : PairwiseCommute T) (α β : Fin d →₀ ℕ) :
    mpow T (α + β) = mpow T α * mpow T β := by
  simp only [mpow, opEval_eq h, ← map_mul, monomial_mul_monomial, one_mul]

theorem mpow_comm (h : PairwiseCommute T) (α β : Fin d →₀ ℕ) :
    mpow T α * mpow T β = mpow T β * mpow T α := by
  rw [← mpow_add h, ← mpow_add h, add_comm]

theorem mpow_zero (h : PairwiseCommute T) : mpow T 0 = 1 := by
  rw [mpow, opEval_eq h, monomial_zero', C_1, map_one]

theorem mpow_single (h : PairwiseCommute T) (i : Fin d) (n : ℕ) :
    mpow T (Finsupp.single i n) = T i ^ n := by
  rw [mpow, opEval_eq h, ← X_pow_eq_monomial, map_pow, opEvalHom_X]

theorem opEval_eq_sum (h : PairwiseCommute T) (p : MvPolynomial (Fin d) ℂ) :
    opEval T p = ∑ β ∈ p.support, p.coeff β • mpow T β := by
  conv_lhs => rw [p.as_sum]
  rw [opEval_eq h, map_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [mpow, opEval_eq h, ← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem mpow_mul_opEval (h : PairwiseCommute T) (α : Fin d →₀ ℕ) (p : MvPolynomial (Fin d) ℂ) :
    mpow T α * opEval T p = ∑ β ∈ p.support, p.coeff β • mpow T (α + β) := by
  rw [opEval_eq_sum h, mul_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [mul_smul_comm, mpow_add h]

/-- The Brehmer defect `Δ_T = ∑_{J ⊆ [d]} (-1)^{|J|} (T^{1_J})^* T^{1_J}`. -/
noncomputable def brehmerDefect (T : Fin d → E →L[ℂ] E) : E →L[ℂ] E :=
  ∑ J ∈ (univ : Finset (Fin d)).powerset,
    (-1 : ℂ) ^ J.card • (star (mpow T (cube J 1)) * mpow T (cube J 1))

/-- The box sum `∑_{α ∈ [0,M)^d} (T^α)^* X T^α`. -/
noncomputable def boxSum (T : Fin d → E →L[ℂ] E) (X : E →L[ℂ] E) (M : ℕ) : E →L[ℂ] E :=
  ∑ α ∈ box d M, star (mpow T α) * X * mpow T α

theorem boxSum_sub (X Y : E →L[ℂ] E) (M : ℕ) :
    boxSum T (X - Y) M = boxSum T X M - boxSum T Y M := by
  simp only [boxSum, mul_sub, sub_mul, sum_sub_distrib]

/-- **Finite inclusion–exclusion reproducing identity.**
`∑_{α ∈ [0,M)^d} (T^α)^* Δ_T T^α = ∑_{J ⊆ [d]} (-1)^{|J|} (T^{M 1_J})^* T^{M 1_J}`. -/
theorem boxSum_brehmerDefect (h : PairwiseCommute T) (M : ℕ) :
    boxSum T (brehmerDefect T) M
      = ∑ J ∈ (univ : Finset (Fin d)).powerset,
          (-1 : ℂ) ^ J.card • (star (mpow T (cube J M)) * mpow T (cube J M)) := by
  rw [← sum_box_telescope (fun γ => star (mpow T γ) * mpow T γ) M, boxSum]
  refine sum_congr rfl fun α _ => ?_
  rw [brehmerDefect, mul_sum, sum_mul]
  refine sum_congr rfl fun J _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, mpow_add h, mpow_comm h α, star_mul]
  simp only [mul_assoc]

theorem norm_pow_le_pow_norm (A : E →L[ℂ] E) (n : ℕ) : ‖A ^ n‖ ≤ ‖A‖ ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

theorem mpow_cube_insert (h : PairwiseCommute T) {a : Fin d} {J : Finset (Fin d)} (ha : a ∉ J)
    (M : ℕ) : mpow T (cube (insert a J) M) = T a ^ M * mpow T (cube J M) := by
  rw [cube, sum_insert ha, mpow_add h, mpow_single h, ← cube]

theorem norm_mpow_cube_le_one (h : PairwiseCommute T) (h1 : ∀ i, ‖T i‖ ≤ 1)
    (J : Finset (Fin d)) (M : ℕ) : ‖mpow T (cube J M)‖ ≤ 1 := by
  induction J using Finset.induction_on with
  | empty => rw [cube_empty, mpow_zero h]; exact ContinuousLinearMap.norm_id_le
  | insert a J ha ih =>
    rw [mpow_cube_insert h ha]
    refine (norm_mul_le _ _).trans ?_
    have : ‖T a ^ M‖ ≤ 1 := (norm_pow_le_pow_norm _ _).trans (pow_le_one₀ (norm_nonneg _) (h1 a))
    nlinarith [norm_nonneg (T a ^ M), norm_nonneg (mpow T (cube J M))]

theorem norm_mpow_cube_le (h : PairwiseCommute T) (h1 : ∀ i, ‖T i‖ ≤ 1)
    {J : Finset (Fin d)} {j : Fin d} (hj : j ∈ J) (M : ℕ) :
    ‖mpow T (cube J M)‖ ≤ ‖T j‖ ^ M := by
  rw [← insert_erase hj, mpow_cube_insert h (notMem_erase j J)]
  refine (norm_mul_le _ _).trans ?_
  have h2 := norm_mpow_cube_le_one h h1 (J.erase j) M
  have h3 := norm_pow_le_pow_norm (T j) M
  nlinarith [norm_nonneg (T j ^ M), pow_nonneg (norm_nonneg (T j)) M]

/-- **Reproducing identity for strict contractions:** if `‖T_i‖ < 1` for all `i`, then
`∑_{α ∈ ℕ^d} (T^α)^* Δ_T T^α = I` (box partial sums converge in operator norm). -/
theorem tendsto_boxSum_brehmerDefect (h : PairwiseCommute T) (h1 : ∀ i, ‖T i‖ < 1) :
    Tendsto (fun M => boxSum T (brehmerDefect T) M) atTop (𝓝 1) := by
  classical
  simp_rw [boxSum_brehmerDefect h]
  have hlim : ∀ J ∈ (univ : Finset (Fin d)).powerset,
      Tendsto (fun M => (-1 : ℂ) ^ J.card • (star (mpow T (cube J M)) * mpow T (cube J M)))
        atTop (𝓝 (if J = ∅ then (1 : E →L[ℂ] E) else 0)) := by
    intro J _
    by_cases hJ : J = ∅
    · subst hJ
      simp [cube_empty, mpow_zero h]
    · simp only [hJ, if_false]
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hJ
      rw [← smul_zero ((-1 : ℂ) ^ J.card)]
      refine Tendsto.const_smul ?_ _
      refine squeeze_zero_norm (a := fun M => (‖T j‖ ^ M) ^ 2) (fun M => ?_) ?_
      · refine (norm_mul_le _ _).trans ?_
        rw [norm_star, ← pow_two]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_mpow_cube_le h (fun i => (h1 i).le) hj M) 2
      · have := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (T j)) (h1 j)
        simpa using this.pow 2
  have := tendsto_finsetSum _ hlim
  simpa using this

theorem mpow_eq_zero_of_nilpotent (h : PairwiseCommute T) {M : ℕ} (hM : ∀ i, T i ^ M = 0)
    {α : Fin d →₀ ℕ} (hα : α ∉ box d M) : mpow T α = 0 := by
  rw [mem_box] at hα
  push Not at hα
  obtain ⟨i, hi⟩ := hα
  rw [← Finsupp.single_add_erase i α, mpow_add h, mpow_single h,
    ← Nat.add_sub_cancel' hi, pow_add, hM i, zero_mul, zero_mul]

theorem boxSum_eq_of_nilpotent (h : PairwiseCommute T) {M : ℕ} (hM : ∀ i, T i ^ M = 0)
    (X : E →L[ℂ] E) {N : ℕ} (hN : M ≤ N) : boxSum T X N = boxSum T X M := by
  refine (sum_subset (box_mono hN) fun α _ hα => ?_).symm
  rw [mpow_eq_zero_of_nilpotent h hM hα, mul_zero]

/-- **Reproducing identity for nilpotent tuples:** if `T_i^M = 0` for all `i`, then
`∑_{α ∈ [0,N)^d} (T^α)^* Δ_T T^α = I` for all `N ≥ M` (a finite sum). -/
theorem boxSum_brehmerDefect_eq_one_of_nilpotent (h : PairwiseCommute T) {M : ℕ}
    (hM : ∀ i, T i ^ M = 0) {N : ℕ} (hN : M ≤ N) : boxSum T (brehmerDefect T) N = 1 := by
  classical
  rw [boxSum_brehmerDefect h, ← sum_erase_add _ _ (empty_mem_powerset _), cube_empty,
    mpow_zero h, star_one, one_mul, card_empty, pow_zero, one_smul, add_eq_right]
  refine sum_eq_zero fun J hJ => ?_
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 (ne_of_mem_erase hJ)
  have : cube J N ∉ box d M := by
    rw [mem_box]; push Not
    exact ⟨j, by simp only [cube_apply, hj, if_true]; exact hN⟩
  rw [mpow_eq_zero_of_nilpotent h hM this, mul_zero, smul_zero]

theorem tendsto_boxSum_brehmerDefect_of_nilpotent (h : PairwiseCommute T) {M : ℕ}
    (hM : ∀ i, T i ^ M = 0) :
    Tendsto (fun N => boxSum T (brehmerDefect T) N) atTop (𝓝 1) :=
  tendsto_atTop_of_eventually_const (i₀ := M)
    fun _ hN => boxSum_brehmerDefect_eq_one_of_nilpotent h hM hN

end Operators

/-! ## The defect dilation bound -/

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {d : ℕ}
  {T : Fin d → E →L[ℂ] E}

theorem inner_boxSum_star_mul (D : E →L[ℂ] E) (M : ℕ) (y z : E) :
    ⟪y, boxSum T (star D * D) M z⟫_ℂ = ∑ α ∈ box d M, ⟪D (mpow T α y), D (mpow T α z)⟫_ℂ := by
  simp only [boxSum, ContinuousLinearMap.sum_apply, inner_sum, ContinuousLinearMap.mul_apply]
  refine sum_congr rfl fun α _ => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem re_inner_boxSum_star_mul (D : E →L[ℂ] E) (M : ℕ) (y : E) :
    (⟪y, boxSum T (star D * D) M y⟫_ℂ).re = ∑ α ∈ box d M, ‖D (mpow T α y)‖ ^ 2 := by
  rw [inner_boxSum_star_mul, Complex.re_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [← TridiskHomogeneousVonNeumann.ofReal_norm_sq_eq_inner, ← Complex.ofReal_pow,
    Complex.ofReal_re]

theorem re_inner_boxSum_star_mul_nonneg (D : E →L[ℂ] E) (M : ℕ) (y : E) :
    0 ≤ (⟪y, boxSum T (star D * D) M y⟫_ℂ).re := by
  rw [re_inner_boxSum_star_mul]; positivity

/-- Toeplitz bound for one Hilbertian defect channel `D`. -/
theorem norm_inner_boxSum_opEval_le (h : PairwiseCommute T) (D : E →L[ℂ] E)
    (p : MvPolynomial (Fin d) ℂ) {S : ℝ}
    (hS : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) → ‖eval z p‖ ≤ S)
    {M K : ℕ} (hK : ∀ β ∈ p.support, ∀ i, β i < K) (x y : E) :
    ‖⟪y, boxSum T (star D * D) M (opEval T p x)⟫_ℂ‖
      ≤ S * √((⟪y, boxSum T (star D * D) M y⟫_ℂ).re)
          * √((⟪x, boxSum T (star D * D) (M + K) x⟫_ℂ).re) := by
  rw [re_inner_boxSum_star_mul, re_inner_boxSum_star_mul, inner_boxSum_star_mul]
  have hrw : ∀ α, ⟪D (mpow T α y), D (mpow T α (opEval T p x))⟫_ℂ
      = ∑ β ∈ p.support, p.coeff β * ⟪D (mpow T α y), D (mpow T (α + β) x)⟫_ℂ := by
    intro α
    rw [← ContinuousLinearMap.mul_apply (mpow T α), mpow_mul_opEval h,
      ContinuousLinearMap.sum_apply, map_sum, inner_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [ContinuousLinearMap.smul_apply, map_smul, inner_smul_right]
  simp_rw [hrw]
  refine norm_toeplitz_le p hS (box d M) (box d (M + K)) ?_ (fun α => D (mpow T α y))
    (fun γ => D (mpow T γ x))
  intro α hα β hβ
  rw [mem_box] at hα ⊢
  intro i
  rw [Finsupp.add_apply]
  have := hα i
  have := hK β hβ i
  omega

theorem exists_bound_support (p : MvPolynomial (Fin d) ℂ) :
    ∃ K, ∀ β ∈ p.support, ∀ i, β i < K := by
  refine ⟨1 + ∑ β ∈ p.support, ∑ i, β i, fun β hβ i => ?_⟩
  have h1 : β i ≤ ∑ i, β i :=
    single_le_sum (f := fun i => β i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have h2 : ∑ i, β i ≤ ∑ β ∈ p.support, ∑ i, β i :=
    single_le_sum (f := fun γ : Fin d →₀ ℕ => ∑ i, γ i) (fun _ _ => Nat.zero_le _) hβ
  omega

theorem sqrt_le_of_le_mul_sq {r c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (h : r ≤ c * t ^ 2) :
    √r ≤ √c * t := by
  calc √r ≤ √(c * t ^ 2) := Real.sqrt_le_sqrt h
    _ = √c * t := by rw [Real.sqrt_mul hc, Real.sqrt_sq ht]

theorem re_inner_le_norm (A : E →L[ℂ] E) (z : E) : (⟪z, A z⟫_ℂ).re ≤ ‖A‖ * ‖z‖ ^ 2 := by
  calc (⟪z, A z⟫_ℂ).re ≤ ‖⟪z, A z⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖z‖ * ‖A z‖ := norm_inner_le_norm _ _
    _ ≤ ‖z‖ * (‖A‖ * ‖z‖) := mul_le_mul_of_nonneg_left (A.le_opNorm z) (norm_nonneg _)
    _ = ‖A‖ * ‖z‖ ^ 2 := by ring

/-- **Krein–Brehmer indefinite defect bound.** Let `T` be a commuting `d`-tuple satisfying the
reproducing identity `∑_{α ∈ ℕ^d} (T^α)^* Δ_T T^α = I` (box partial sums converging in norm;
e.g. strict contractions or nilpotent tuples), and split `Δ_T = D₊^* D₊ - D₋^* D₋`. If the
negative channel satisfies `‖∑_{α ∈ [0,M)^d} (T^α)^* D₋^* D₋ T^α‖ ≤ q` for all large `M`, then
`‖p(T)‖ ≤ (1 + 2q) sup_{𝕋^d} |p|` for every polynomial `p`. -/
theorem norm_opEval_le_of_defect_split (h : PairwiseCommute T) (Dp Dm : E →L[ℂ] E)
    (hΔ : brehmerDefect T = star Dp * Dp - star Dm * Dm)
    (hrep : Tendsto (fun M => boxSum T (brehmerDefect T) M) atTop (𝓝 1))
    {q : ℝ} (hq : ∀ᶠ M in atTop, ‖boxSum T (star Dm * Dm) M‖ ≤ q)
    (p : MvPolynomial (Fin d) ℂ) {S : ℝ}
    (hS : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) → ‖eval z p‖ ≤ S) :
    ‖opEval T p‖ ≤ (1 + 2 * q) * S := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS (fun _ => 1) (fun _ => by simp))
  have hq0 : 0 ≤ q := by
    obtain ⟨M, hM⟩ := hq.exists
    exact (norm_nonneg _).trans hM
  obtain ⟨K, hK⟩ := exists_bound_support p
  refine TridiskHomogeneousVonNeumann.opNorm_le_of_inner_le _ (by positivity) fun x y => ?_
  rw [norm_inner_symm]
  set P := opEval T p
  set Q : ℕ → E →L[ℂ] E := fun M => boxSum T (brehmerDefect T) M with hQ
  have hsplit : ∀ M, Q M = boxSum T (star Dp * Dp) M - boxSum T (star Dm * Dm) M :=
    fun M => by simp only [Q, hΔ, boxSum_sub]
  have hbound : ∀ᶠ M in atTop, ‖⟪y, Q M (P x)⟫_ℂ‖
      ≤ S * (√(‖Q M‖ + q) * √(‖Q (M + K)‖ + q) + q) * (‖x‖ * ‖y‖) := by
    have hqK : ∀ᶠ M in atTop, ‖boxSum T (star Dm * Dm) (M + K)‖ ≤ q :=
      (tendsto_add_atTop_nat K).eventually hq
    filter_upwards [hq, hqK] with M hM hMK
    have hp : ∀ N z, (⟪z, boxSum T (star Dp * Dp) N z⟫_ℂ).re
        = (⟪z, Q N z⟫_ℂ).re + (⟪z, boxSum T (star Dm * Dm) N z⟫_ℂ).re := by
      intro N z
      rw [hsplit, ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re]
      ring
    have hyp : √((⟪y, boxSum T (star Dp * Dp) M y⟫_ℂ).re) ≤ √(‖Q M‖ + q) * ‖y‖ := by
      refine sqrt_le_of_le_mul_sq (by positivity) (norm_nonneg _) ?_
      rw [hp]
      have := re_inner_le_norm (Q M) y
      have := re_inner_le_norm (boxSum T (star Dm * Dm) M) y
      nlinarith [sq_nonneg ‖y‖]
    have hxp : √((⟪x, boxSum T (star Dp * Dp) (M + K) x⟫_ℂ).re)
        ≤ √(‖Q (M + K)‖ + q) * ‖x‖ := by
      refine sqrt_le_of_le_mul_sq (by positivity) (norm_nonneg _) ?_
      rw [hp]
      have := re_inner_le_norm (Q (M + K)) x
      have := re_inner_le_norm (boxSum T (star Dm * Dm) (M + K)) x
      nlinarith [sq_nonneg ‖x‖]
    have hym : √((⟪y, boxSum T (star Dm * Dm) M y⟫_ℂ).re) ≤ √q * ‖y‖ := by
      refine sqrt_le_of_le_mul_sq hq0 (norm_nonneg _) ?_
      have := re_inner_le_norm (boxSum T (star Dm * Dm) M) y
      nlinarith [sq_nonneg ‖y‖]
    have hxm : √((⟪x, boxSum T (star Dm * Dm) (M + K) x⟫_ℂ).re) ≤ √q * ‖x‖ := by
      refine sqrt_le_of_le_mul_sq hq0 (norm_nonneg _) ?_
      have := re_inner_le_norm (boxSum T (star Dm * Dm) (M + K)) x
      nlinarith [sq_nonneg ‖x‖]
    have bp := norm_inner_boxSum_opEval_le h Dp p hS (M := M) hK x y
    have bm := norm_inner_boxSum_opEval_le h Dm p hS (M := M) hK x y
    have hqq : √q * √q = q := Real.mul_self_sqrt hq0
    have hlhs : ⟪y, Q M (P x)⟫_ℂ = ⟪y, boxSum T (star Dp * Dp) M (P x)⟫_ℂ
        - ⟪y, boxSum T (star Dm * Dm) M (P x)⟫_ℂ := by
      rw [hsplit, ContinuousLinearMap.sub_apply, inner_sub_right]
    rw [hlhs]
    refine (norm_sub_le _ _).trans ?_
    have e1 : S * √((⟪y, boxSum T (star Dp * Dp) M y⟫_ℂ).re)
          * √((⟪x, boxSum T (star Dp * Dp) (M + K) x⟫_ℂ).re)
        ≤ S * (√(‖Q M‖ + q) * ‖y‖) * (√(‖Q (M + K)‖ + q) * ‖x‖) := by
      gcongr
    have e2 : S * √((⟪y, boxSum T (star Dm * Dm) M y⟫_ℂ).re)
          * √((⟪x, boxSum T (star Dm * Dm) (M + K) x⟫_ℂ).re)
        ≤ S * (√q * ‖y‖) * (√q * ‖x‖) := by
      gcongr
    have e3 : S * (√q * ‖y‖) * (√q * ‖x‖) = S * q * (‖x‖ * ‖y‖) := by
      rw [show S * (√q * ‖y‖) * (√q * ‖x‖) = S * (√q * √q) * (‖x‖ * ‖y‖) by ring, hqq]
    calc _ ≤ S * (√(‖Q M‖ + q) * ‖y‖) * (√(‖Q (M + K)‖ + q) * ‖x‖) + S * q * (‖x‖ * ‖y‖) :=
          add_le_add (bp.trans e1) (bm.trans (e2.trans e3.le))
      _ = _ := by ring
  have hQ1 : Tendsto (fun M => ‖Q M‖) atTop (𝓝 ‖(1 : E →L[ℂ] E)‖) := hrep.norm
  have hQ2 : Tendsto (fun M => ‖Q (M + K)‖) atTop (𝓝 ‖(1 : E →L[ℂ] E)‖) :=
    (hrep.comp (tendsto_add_atTop_nat K)).norm
  have hlimL : Tendsto (fun M => ‖⟪y, Q M (P x)⟫_ℂ‖) atTop (𝓝 ‖⟪y, P x⟫_ℂ‖) := by
    have h1 : Tendsto (fun M => Q M (P x)) atTop (𝓝 (P x)) := by
      have := ((ContinuousLinearMap.apply ℂ E (P x)).continuous.tendsto 1).comp hrep
      simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.one_apply] at this
      exact this
    exact (tendsto_const_nhds.inner h1).norm
  have hlimR : Tendsto (fun M => S * (√(‖Q M‖ + q) * √(‖Q (M + K)‖ + q) + q) * (‖x‖ * ‖y‖))
      atTop (𝓝 (S * (√(‖(1 : E →L[ℂ] E)‖ + q) * √(‖(1 : E →L[ℂ] E)‖ + q) + q)
        * (‖x‖ * ‖y‖))) := by
    refine ((tendsto_const_nhds.mul (((hQ1.add_const q).sqrt.mul
      (hQ2.add_const q).sqrt).add_const q)).mul tendsto_const_nhds)
  have hfin := le_of_tendsto_of_tendsto hlimL hlimR hbound
  have h1n : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  rw [Real.mul_self_sqrt (by positivity)] at hfin
  calc ‖⟪y, P x⟫_ℂ‖ ≤ _ := hfin
    _ ≤ (1 + 2 * q) * S * ‖x‖ * ‖y‖ := by
      have := mul_nonneg hS0 (mul_nonneg (norm_nonneg x) (norm_nonneg y))
      nlinarith

/-- Nilpotent form: all sums are finite and `q` is the norm of a single finite sum. -/
theorem norm_opEval_le_of_defect_split_of_nilpotent (h : PairwiseCommute T) {M : ℕ}
    (hM : ∀ i, T i ^ M = 0) (Dp Dm : E →L[ℂ] E)
    (hΔ : brehmerDefect T = star Dp * Dp - star Dm * Dm)
    (p : MvPolynomial (Fin d) ℂ) {S : ℝ}
    (hS : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) → ‖eval z p‖ ≤ S) :
    ‖opEval T p‖ ≤ (1 + 2 * ‖boxSum T (star Dm * Dm) M‖) * S :=
  norm_opEval_le_of_defect_split h Dp Dm hΔ (tendsto_boxSum_brehmerDefect_of_nilpotent h hM)
    (eventually_atTop.2 ⟨M, fun _ hN => by rw [boxSum_eq_of_nilpotent h hM _ hN]⟩) p hS

/-- **Brehmer–von Neumann inequality for pure tuples.** If `Δ_T ≥ 0` and the reproducing
identity holds (e.g. strict contractions or nilpotent tuples), then `‖p(T)‖ ≤ sup_{𝕋^d} |p|`
for all `d`. Only `Δ_T ≥ 0` for the full tuple is needed (the sub-tuple conditions of
Brehmer's theorem follow from purity). -/
theorem norm_opEval_le_of_brehmerDefect_nonneg (h : PairwiseCommute T)
    (hΔ : 0 ≤ brehmerDefect T)
    (hrep : Tendsto (fun M => boxSum T (brehmerDefect T) M) atTop (𝓝 1))
    (p : MvPolynomial (Fin d) ℂ) {S : ℝ}
    (hS : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) → ‖eval z p‖ ≤ S) :
    ‖opEval T p‖ ≤ S := by
  set D := CFC.sqrt (brehmerDefect T)
  have hD : brehmerDefect T = star D * D - star (0 : E →L[ℂ] E) * 0 := by
    rw [mul_zero, sub_zero, (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,
      CFC.sqrt_mul_sqrt_self _ hΔ]
  have := norm_opEval_le_of_defect_split h D 0 hD hrep (q := 0)
    (Eventually.of_forall fun M => by simp [boxSum]) p hS
  simpa using this

/-- Brehmer–von Neumann for strict contractions with `Δ_T ≥ 0`. -/
theorem norm_opEval_le_of_brehmerDefect_nonneg_of_norm_lt_one (h : PairwiseCommute T)
    (h1 : ∀ i, ‖T i‖ < 1) (hΔ : 0 ≤ brehmerDefect T)
    (p : MvPolynomial (Fin d) ℂ) {S : ℝ}
    (hS : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) → ‖eval z p‖ ≤ S) :
    ‖opEval T p‖ ≤ S :=
  norm_opEval_le_of_brehmerDefect_nonneg h hΔ (tendsto_boxSum_brehmerDefect h h1) p hS

end Dilation

/-! ## Pairs: doubly commuting contractions and Andô's inequality -/

section Pairs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem pairwiseCommute_pair {A B : E →L[ℂ] E} (hAB : Commute A B) :
    PairwiseCommute ![A, B] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hAB, hAB.symm, Commute.refl]

/-- For `d = 2`: `Δ_T = I - T₁^*T₁ - T₂^*T₂ + (T₁T₂)^*(T₁T₂)`. -/
theorem brehmerDefect_pair {A B : E →L[ℂ] E} (hAB : Commute A B) :
    brehmerDefect ![A, B] = 1 - star A * A - star B * B + star (A * B) * (A * B) := by
  have h := pairwiseCommute_pair hAB
  have hU : (univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  have c0 : cube ({0} : Finset (Fin 2)) 1 = Finsupp.single 0 1 := by simp [cube]
  have c1 : cube ({1} : Finset (Fin 2)) 1 = Finsupp.single 1 1 := by simp [cube]
  have c01 : cube ({0, 1} : Finset (Fin 2)) 1 = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    simp [cube]
  rw [brehmerDefect, hU, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton, cube_empty, c0, c1, c01, mpow_add h, mpow_single h, mpow_single h, mpow_zero h]
  simp only [card_empty, card_singleton, pow_zero, pow_one, one_smul, star_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show ({0, 1} : Finset (Fin 2)).card = 2 by decide]
  simp only [neg_one_sq, one_smul, neg_smul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  abel

theorem one_sub_star_mul_self_nonneg {A : E →L[ℂ] E} (hA : ‖A‖ ≤ 1) : 0 ≤ 1 - star A * A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨?_, fun x => ?_⟩
  · refine IsSelfAdjoint.sub (IsSelfAdjoint.one _) ?_
    exact IsSelfAdjoint.star_mul_self A
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, inner_sub_left, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [map_sub, ← TridiskHomogeneousVonNeumann.ofReal_norm_sq_eq_inner,
      ← TridiskHomogeneousVonNeumann.ofReal_norm_sq_eq_inner]
    simp only [← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re]
    have : ‖A x‖ ≤ ‖x‖ := (A.le_opNorm x).trans (by nlinarith [norm_nonneg x])
    nlinarith [norm_nonneg (A x)]

/-- For doubly commuting contractions (`AB = BA`, `AB^* = B^*A`),
`Δ = (I - A^*A)(I - B^*B) ≥ 0`. -/
theorem brehmerDefect_pair_nonneg {A B : E →L[ℂ] E} (hAB : Commute A B)
    (hAB' : Commute A (star B)) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    0 ≤ brehmerDefect ![A, B] := by
  have hsAsB : Commute (star A) (star B) := hAB.star_star
  have hsAB : Commute (star A) B := by simpa using hAB'.star_star
  have hprod : brehmerDefect ![A, B] = (1 - star A * A) * (1 - star B * B) := by
    rw [brehmerDefect_pair hAB]
    have : star A * A * (star B * B) = star (A * B) * (A * B) := by
      calc star A * A * (star B * B) = star A * (A * star B) * B := by simp only [mul_assoc]
        _ = star A * (star B * A) * B := by rw [hAB'.eq]
        _ = (star A * star B) * (A * B) := by simp only [mul_assoc]
        _ = (star B * star A) * (A * B) := by rw [hsAsB.eq]
        _ = star (A * B) * (A * B) := by rw [star_mul]
    rw [← this]
    noncomm_ring
  rw [hprod]
  have hc : Commute (star A * A) (star B * B) :=
    Commute.mul_left (Commute.mul_right hsAsB hsAB) (Commute.mul_right hAB' hAB)
  refine Commute.mul_nonneg (one_sub_star_mul_self_nonneg hA) (one_sub_star_mul_self_nonneg hB) ?_
  exact Commute.sub_left (Commute.one_left _) (Commute.sub_right (Commute.one_right _) hc)

/-- **Andô's inequality for doubly commuting contractions**, in the form of the hypothesis
`AndoPair` of `TridiskHomogeneousVonNeumann`: proved via the positive Brehmer defect of the
strict contractions `(rA, rB)` and `r → 1⁻`. -/
theorem andoPair_of_doubly_commuting {A B : E →L[ℂ] E} (hAB : Commute A B)
    (hAB' : Commute A (star B)) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    TridiskHomogeneousVonNeumann.AndoPair A B := by
  intro s e α β S hS
  set f : ℝ → E →L[ℂ] E :=
    fun r => ∑ t ∈ s, e t • (((r : ℂ) • A) ^ α t * ((r : ℂ) • B) ^ β t) with hf
  have hcont : Continuous f := by
    simp only [hf]
    fun_prop
  have hlim : Tendsto f (𝓝[<] 1) (𝓝 (∑ t ∈ s, e t • (A ^ α t * B ^ β t))) := by
    have := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simpa [hf] using this
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  obtain ⟨hr0, hr1⟩ := hr
  set A' := (r : ℂ) • A
  set B' := (r : ℂ) • B
  have hnorm : ∀ X : E →L[ℂ] E, ‖X‖ ≤ 1 → ‖(r : ℂ) • X‖ ≤ r := fun X hX => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    nlinarith [norm_nonneg X]
  have hA'B' : Commute A' B' := (hAB.smul_left _).smul_right _
  have hstar : star B' = (r : ℂ) • star B := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]
  have hA'B'' : Commute A' (star B') := by
    rw [hstar]; exact (hAB'.smul_left _).smul_right _
  set T : Fin 2 → E →L[ℂ] E := ![A', B']
  have hT := pairwiseCommute_pair hA'B'
  have hT1 : ∀ i, ‖T i‖ < 1 := by
    intro i; fin_cases i
    · exact (hnorm A hA).trans_lt hr1
    · exact (hnorm B hB).trans_lt hr1
  have hΔ := brehmerDefect_pair_nonneg hA'B' hA'B'' ((hnorm A hA).trans hr1.le)
    ((hnorm B hB).trans hr1.le)
  set p : MvPolynomial (Fin 2) ℂ := ∑ t ∈ s, C (e t) * X 0 ^ α t * X 1 ^ β t
  have hfp : f r = opEval T p := by
    rw [opEval_eq hT]
    simp only [p, map_sum, map_mul, map_pow, opEvalHom_X, hf]
    refine sum_congr rfl fun t _ => ?_
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def, smul_mul_assoc]
    rfl
  rw [hfp]
  refine norm_opEval_le_of_brehmerDefect_nonneg_of_norm_lt_one hT hT1 hΔ p (fun z hz => ?_)
  have := hS (z 0) (z 1) (hz 0).le (hz 1).le
  simpa [p] using this

/-- Without purity, `Δ_T ≥ 0` does not imply von Neumann's inequality: on `ℂ`, the pair
`(I, 2I)` has `Δ_T = 0`, while `‖p(T)‖ = 2 > 1 = sup_{𝕋²} |p|` for `p = z₂`. -/
theorem brehmerDefect_nonneg_not_sufficient :
    brehmerDefect (![1, (2 : ℂ) • 1] : Fin 2 → ℂ →L[ℂ] ℂ) = 0 ∧
      (∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ = 1) → ‖eval z (X 1 : MvPolynomial (Fin 2) ℂ)‖ ≤ 1) ∧
      ‖opEval (![1, (2 : ℂ) • 1] : Fin 2 → ℂ →L[ℂ] ℂ) (X 1)‖ = 2 := by
  have hc : Commute (1 : ℂ →L[ℂ] ℂ) ((2 : ℂ) • 1) := Commute.one_left _
  refine ⟨?_, fun z hz => by simp [hz 1], ?_⟩
  · rw [brehmerDefect_pair hc]
    simp only [star_one, one_mul, star_smul, star_one]
    rw [show star (2 : ℂ) = 2 by simp]
    simp only [smul_mul_smul, mul_one]
    abel_nf
  · rw [opEval_eq (pairwiseCommute_pair hc), opEvalHom_X]
    simp [norm_smul]

end Pairs

end OperatorTheoryNotes.KreinBrehmerDefectDilation
