import Mathlib
import OperatorTheoryNotes.TridiskHomogeneousVonNeumann
import OperatorTheoryNotes.KreinBrehmerDefectDilation

/-!
# Andô's dilation theorem and von Neumann's inequality for pairs

For commuting contractions `A, B` on a complex Hilbert space `H` we prove Andô's inequality
`‖q(A, B)‖ ≤ sup_{D̄²} |q|` for every two-variable polynomial, in the form of the hypothesis
`TridiskHomogeneousVonNeumann.AndoPair`, with no restriction on `H` (any dimension).

Construction (Andô 1963, with Halmos's unitary dilation of a partial isometry replacing the
dimension count). Let `0 < ‖A‖, ‖B‖ < 1` first. On `K = ℓ²(Option (ℕ × (Bool ⊕ Bool)); H)`
(the coordinate `none` carries `H`, the coordinates `some (k, ·)` form the `k`-th block `H⁴`)
the Schäffer-type maps `W_A x = (A x₀, D_A x₀, 0, x shifted by one slot)` are isometries
(`D_A = (1 - A^*A)^{1/2}`), and `W_A W_B` shifts by one block. The partial isometry
`U = u' (1 - (AB)^*AB)^{-1} u^*` on `H²`, with `u = (D_A B, D_B)`, `u' = (D_B A, D_A)`, maps
`u h ↦ u' h`; Halmos's matrix `G = [[U, 1 - UU^*], [1 - U^*U, U^*]]` is unitary on `H⁴` and
the block-diagonal lift `Γ` of `G` satisfies `Γ W_A W_B = W_B W_A Γ`. Hence
`V₁ = Γ W_A`, `V₂ = W_B Γ^*` are commuting isometries with `P_H V₁ = A P_H`,
`P_H V₂ = B P_H`. Brehmer's theorem for the pure pair `(rV₁, rV₂)` (defect `(1 - r²)² ≥ 0`)
and compression to `H` give the inequality for `(rA, rB)`; two limits `r → 1⁻` remove the
strictness assumptions.

Main results:

* `halmosUnitary_conjTranspose_mul`, `halmosUnitary_mul_conjTranspose`: unitarity of
  Halmos's dilation of a partial isometry over any star ring.
* `andoPair_of_isometric_dilation`: a commuting isometric co-extension yields `AndoPair`.
* `andoPair_of_norm_lt_one`, `andoPair`: **Andô's inequality** for commuting contractions.
* `norm_triOp_le`: the homogeneous tridisk inequality
  `‖p(T₁, T₂, T₃)‖ ≤ tridiskConstant · sup_{D̄³} |p|` (`tridiskConstant < 21.38`) for all
  commuting contraction triples, with no further hypothesis.
-/

open Finset Filter Topology ComplexConjugate
open scoped InnerProductSpace Matrix

namespace OperatorTheoryNotes.AndoDilationTheorem

/-! ## Halmos's unitary dilation of a partial isometry -/

section Halmos

variable {R : Type*} [Ring R] [StarRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- Halmos's matrix `[[U, 1 - UU^*], [1 - U^*U, U^*]]`. -/
def halmosUnitary (U : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks U (1 - U * Uᴴ) (1 - Uᴴ * U) Uᴴ

theorem halmosUnitary_conjTranspose (U : Matrix n n R) :
    (halmosUnitary U)ᴴ = halmosUnitary Uᴴ := by
  simp [halmosUnitary, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul]

theorem halmos_aux {X Y : Matrix n n R} (h1 : X * Y * X = X) (h2 : Y * X * Y = Y) :
    Matrix.fromBlocks Y (1 - Y * X) (1 - X * Y) X * Matrix.fromBlocks X (1 - X * Y) (1 - Y * X) Y
      = 1 := by
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hP : Y * X * (Y * X) = Y * X := by rw [← mul_assoc, h2]
  have hQ : X * Y * (X * Y) = X * Y := by rw [← mul_assoc, h1]
  have hYXY : Y * (X * Y) = Y := by rw [← mul_assoc, h2]
  have hXYX : X * (Y * X) = X := by rw [← mul_assoc, h1]
  congr 1
  · rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hP]; abel
  · rw [mul_sub, sub_mul, mul_one, one_mul, hYXY, h2]; abel
  · rw [sub_mul, mul_sub, one_mul, mul_one, hXYX, h1]; abel
  · rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hQ]; abel

/-- `G^* G = 1` for Halmos's matrix of a partial isometry (`U U^* U = U`). -/
theorem halmosUnitary_conjTranspose_mul {U : Matrix n n R} (hU : U * Uᴴ * U = U) :
    (halmosUnitary U)ᴴ * halmosUnitary U = 1 := by
  have h2 : Uᴴ * U * Uᴴ = Uᴴ := by
    simpa [Matrix.conjTranspose_mul, mul_assoc] using congrArg Matrix.conjTranspose hU
  rw [halmosUnitary_conjTranspose, halmosUnitary, halmosUnitary, Matrix.conjTranspose_conjTranspose]
  exact halmos_aux hU h2

/-- `G G^* = 1` for Halmos's matrix of a partial isometry. -/
theorem halmosUnitary_mul_conjTranspose {U : Matrix n n R} (hU : U * Uᴴ * U = U) :
    halmosUnitary U * (halmosUnitary U)ᴴ = 1 := by
  have h2 : Uᴴ * U * Uᴴ = Uᴴ := by
    simpa [Matrix.conjTranspose_mul, mul_assoc] using congrArg Matrix.conjTranspose hU
  rw [halmosUnitary_conjTranspose, halmosUnitary, halmosUnitary, Matrix.conjTranspose_conjTranspose]
  exact halmos_aux h2 hU

end Halmos

/-! ## Summation lemmas -/

section Sums

theorem hasSum_option_iff {α : Type*} {f : Option α → ℝ} {s : ℝ} :
    HasSum f s ↔ HasSum (fun a => f (some a)) (s - f none) := by
  classical
  have hF : ∀ t, HasSum (Function.update f none 0 ∘ some) t ↔
      HasSum (Function.update f none 0) t := fun t =>
    (Option.some_injective α).hasSum_iff (fun x hx => by
      rcases x with _ | a
      · simp
      · exact absurd ⟨a, rfl⟩ hx)
  have hc : Function.update f none 0 ∘ some = fun a => f (some a) := by
    funext a; simp
  constructor
  · intro h
    have := h.update none 0
    rw [← hF, hc] at this
    convert this using 1; ring
  · intro h
    rw [← hc, hF] at h
    have := h.update none (f none)
    rw [Function.update_idem, Function.update_eq_self] at this
    convert this using 1; simp

theorem hasSum_prod_of_fiber {ι : Type*} [Fintype ι] {g : ℕ × ι → ℝ} (hg : 0 ≤ g) {s : ℝ}
    (h : HasSum (fun k => ∑ i, g (k, i)) s) : HasSum g s := by
  have hs : Summable g := (summable_prod_of_nonneg hg).2
    ⟨fun k => (hasSum_fintype _).summable, by simpa [tsum_fintype] using h.summable⟩
  have := hs.hasSum.prod_fiberwise (fun k => hasSum_fintype (fun i => g (k, i)))
  rw [h.unique this]
  exact hs.hasSum

end Sums

/-! ## Block operators on `H⁴` -/

section Blocks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Matrix-vector product with operator entries. -/
def blockApply {ι : Type*} [Fintype ι] (G : Matrix ι ι (H →L[ℂ] H)) (a : ι → H) : ι → H :=
  fun i => ∑ j, G i j (a j)

theorem sum_inner_blockApply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι (H →L[ℂ] H)) (hG : Gᴴ * G = 1) (a b : ι → H) :
    ∑ i, ⟪blockApply G a i, blockApply G b i⟫_ℂ = ∑ j, ⟪a j, b j⟫_ℂ := by
  simp only [blockApply]
  have hexp : ∀ i, ⟪∑ j, G i j (a j), ∑ l, G i l (b l)⟫_ℂ
      = ∑ j, ∑ l, ⟪G i j (a j), G i l (b l)⟫_ℂ := fun i => by
    rw [sum_inner]; simp_rw [inner_sum]
  rw [Finset.sum_congr rfl fun i _ => hexp i, Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have key : ∀ l, ∑ i, ⟪G i j (a j), G i l (b l)⟫_ℂ = ⟪a j, ((Gᴴ * G) j l) (b l)⟫_ℂ := by
    intro l
    rw [Matrix.mul_apply, sum_apply, inner_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  calc ∑ l, ∑ i, ⟪G i j (a j), G i l (b l)⟫_ℂ
      = ∑ l, ⟪a j, ((Gᴴ * G) j l) (b l)⟫_ℂ := sum_congr rfl fun l _ => key l
    _ = ∑ l, ⟪a j, ((1 : Matrix ι ι (H →L[ℂ] H)) j l) (b l)⟫_ℂ := by rw [hG]
    _ = ⟪a j, b j⟫_ℂ := by
        rw [Finset.sum_eq_single j (fun l _ hl => by rw [Matrix.one_apply_ne (Ne.symm hl)]; simp)
          (by simp), Matrix.one_apply_eq]
        simp

theorem sum_norm_sq_blockApply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι (H →L[ℂ] H)) (hG : Gᴴ * G = 1) (a : ι → H) :
    ∑ i, ‖blockApply G a i‖ ^ 2 = ∑ j, ‖a j‖ ^ 2 := by
  have h := sum_inner_blockApply G hG a a
  have h2 : ∀ v : H, ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := fun v => by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [h2]
  exact h

theorem blockApply_mul {ι : Type*} [Fintype ι] (G G' : Matrix ι ι (H →L[ℂ] H)) (a : ι → H) :
    blockApply G (blockApply G' a) = blockApply (G * G') a := by
  funext i
  simp only [blockApply, map_sum, Matrix.mul_apply, sum_apply, mul_apply_eq_comp]
  exact Finset.sum_comm

theorem blockApply_one {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → H) :
    blockApply (1 : Matrix ι ι (H →L[ℂ] H)) a = a := by
  funext i
  simp only [blockApply]
  rw [Finset.sum_eq_single i (fun l _ hl => by rw [Matrix.one_apply_ne hl.symm]; simp)
    (by simp), Matrix.one_apply_eq]
  simp

end Blocks

/-! ## The dilation space and the Schäffer–Andô operators -/

section Space

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Index set: `none` is the copy of `H`, `some (k, j)` is the coordinate `j` of block `k`;
`.inl s` / `.inr s` is slot `s` in the first / second half of the block. -/
abbrev Idx := Option (ℕ × (Bool ⊕ Bool))

variable (H) in
/-- The dilation space `ℓ²(Idx; H)`. -/
abbrev Dil := lp (fun _ : Idx => H) 2

theorem memℓp_two {f : Idx → H} (h : Summable fun i => ‖f i‖ ^ 2) :
    Memℓp f 2 :=
  memℓp_gen (by simpa using h)

theorem hasSum_norm_sq (x : Dil H) : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) x

/-- An isometry of `ℓ²(Idx; H)` given by a linear map on functions preserving the
`ℓ²`-norm. -/
noncomputable def isoOfFun (Φ : (Idx → H) →ₗ[ℂ] (Idx → H))
    (hΦ : ∀ x : Dil H, HasSum (fun i => ‖Φ x i‖ ^ 2) (‖x‖ ^ 2)) : Dil H →L[ℂ] Dil H :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨Φ x, memℓp_two (hΦ x).summable⟩
      map_add' := fun x y => lp.ext (by
        change Φ (⇑(x + y)) = Φ ⇑x + Φ ⇑y
        rw [lp.coeFn_add, map_add])
      map_smul' := fun c x => lp.ext (by
        change Φ (⇑(c • x)) = c • Φ ⇑x
        rw [lp.coeFn_smul, map_smul]) }
    1 (fun x => by
      rw [one_mul]
      refine le_of_eq ?_
      have h1 := hasSum_norm_sq (⟨Φ x, memℓp_two (hΦ x).summable⟩ : Dil H)
      have h2 := (hΦ x).unique h1
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2.symm))

theorem isoOfFun_apply (Φ : (Idx → H) →ₗ[ℂ] (Idx → H))
    (hΦ : ∀ x : Dil H, HasSum (fun i => ‖Φ x i‖ ^ 2) (‖x‖ ^ 2)) (x : Dil H) :
    (isoOfFun Φ hΦ x : Idx → H) = Φ x := rfl

theorem norm_isoOfFun (Φ : (Idx → H) →ₗ[ℂ] (Idx → H))
    (hΦ : ∀ x : Dil H, HasSum (fun i => ‖Φ x i‖ ^ 2) (‖x‖ ^ 2)) (x : Dil H) :
    ‖isoOfFun Φ hΦ x‖ = ‖x‖ := by
  have h1 := hasSum_norm_sq (isoOfFun Φ hΦ x)
  rw [isoOfFun_apply] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((hΦ x).unique h1).symm

/-- The Schäffer-type map `x ↦ (P x₀, Q x₀, 0, x shifted by one slot)`. -/
def shiftFun (P Q : H →L[ℂ] H) (x : Idx → H) : Idx → H
  | none => P (x none)
  | some (0, .inl false) => Q (x none)
  | some (0, .inr false) => 0
  | some (k + 1, .inl false) => x (some (k, .inl true))
  | some (k + 1, .inr false) => x (some (k, .inr true))
  | some (k, .inl true) => x (some (k, .inl false))
  | some (k, .inr true) => x (some (k, .inr false))

/-- The slot shift on indices. -/
def shiftIdx : Idx → Idx
  | none => some (0, .inl false)
  | some (k, .inl false) => some (k, .inl true)
  | some (k, .inl true) => some (k + 1, .inl false)
  | some (k, .inr false) => some (k, .inr true)
  | some (k, .inr true) => some (k + 1, .inr false)

theorem shiftIdx_injective : Function.Injective shiftIdx := by
  intro a b h
  rcases a with _ | ⟨k, (_ | _) | (_ | _)⟩ <;> rcases b with _ | ⟨l, (_ | _) | (_ | _)⟩ <;>
    simp [shiftIdx] at h ⊢ <;> omega

/-- `shiftFun` as a linear map. -/
def shiftLin (P Q : H →L[ℂ] H) : (Idx → H) →ₗ[ℂ] (Idx → H) where
  toFun := shiftFun P Q
  map_add' x y := by
    funext i
    rcases i with _ | ⟨_ | k, (_ | _) | (_ | _)⟩ <;> simp [shiftFun]
  map_smul' c x := by
    funext i
    rcases i with _ | ⟨_ | k, (_ | _) | (_ | _)⟩ <;> simp [shiftFun]

theorem hasSum_shiftFun (P Q : H →L[ℂ] H) (hPQ : ∀ h, ‖P h‖ ^ 2 + ‖Q h‖ ^ 2 = ‖h‖ ^ 2)
    {x : Idx → H} {s : ℝ} (hx : HasSum (fun i => ‖x i‖ ^ 2) s) :
    HasSum (fun i => ‖shiftFun P Q x i‖ ^ 2) s := by
  classical
  set f : Idx → ℝ := fun i => ‖shiftFun P Q x i‖ ^ 2 - if i = none then ‖P (x none)‖ ^ 2 else 0
    with hf
  have h1 : HasSum (f ∘ shiftIdx) (‖Q (x none)‖ ^ 2 - ‖x none‖ ^ 2 + s) := by
    have := hx.update none (‖Q (x none)‖ ^ 2)
    convert this using 1
    funext j
    rcases j with _ | ⟨k, (_ | _) | (_ | _)⟩ <;> simp [hf, shiftIdx, shiftFun]
  have h2 : HasSum f (‖Q (x none)‖ ^ 2 - ‖x none‖ ^ 2 + s) := by
    refine (shiftIdx_injective.hasSum_iff (fun i hi => ?_)).1 h1
    rcases i with _ | ⟨_ | k, (_ | _) | (_ | _)⟩
    · simp [hf, shiftFun]
    · exact absurd ⟨none, rfl⟩ hi
    · exact absurd ⟨some (0, .inl false), rfl⟩ hi
    · simp [hf, shiftFun]
    · exact absurd ⟨some (0, .inr false), rfl⟩ hi
    · exact absurd ⟨some (k, .inl true), rfl⟩ hi
    · exact absurd ⟨some (k + 1, .inl false), rfl⟩ hi
    · exact absurd ⟨some (k, .inr true), rfl⟩ hi
    · exact absurd ⟨some (k + 1, .inr false), rfl⟩ hi
  have h3 := h2.add (hasSum_ite_eq none (‖P (x none)‖ ^ 2))
  convert h3 using 1
  · funext i; simp [hf]
  · have := hPQ (x none); linarith

/-- The block-diagonal lift of an operator matrix on `H⁴`. -/
def liftFun (G : Matrix (Bool ⊕ Bool) (Bool ⊕ Bool) (H →L[ℂ] H)) (x : Idx → H) : Idx → H
  | none => x none
  | some p => ∑ j, G p.2 j (x (some (p.1, j)))

/-- `liftFun` as a linear map. -/
def liftLin (G : Matrix (Bool ⊕ Bool) (Bool ⊕ Bool) (H →L[ℂ] H)) :
    (Idx → H) →ₗ[ℂ] (Idx → H) where
  toFun := liftFun G
  map_add' x y := by
    funext i
    rcases i with _ | p <;> simp [liftFun, sum_add_distrib]
  map_smul' c x := by
    funext i
    rcases i with _ | p <;> simp [liftFun, smul_sum]

theorem hasSum_liftFun (G : Matrix (Bool ⊕ Bool) (Bool ⊕ Bool) (H →L[ℂ] H)) (hG : Gᴴ * G = 1)
    {x : Idx → H} {s : ℝ} (hx : HasSum (fun i => ‖x i‖ ^ 2) s) :
    HasSum (fun i => ‖liftFun G x i‖ ^ 2) s := by
  rw [hasSum_option_iff] at hx ⊢
  have h1 : HasSum (fun k => ∑ j, ‖x (some (k, j))‖ ^ 2) (s - ‖x none‖ ^ 2) :=
    hx.prod_fiberwise (fun k => hasSum_fintype _)
  refine hasSum_prod_of_fiber (fun p => by positivity) ?_
  convert h1 using 1
  · funext k
    exact sum_norm_sq_blockApply G hG (fun j => x (some (k, j)))
  · rfl

theorem liftFun_liftFun (G G' : Matrix (Bool ⊕ Bool) (Bool ⊕ Bool) (H →L[ℂ] H)) (x : Idx → H) :
    liftFun G (liftFun G' x) = liftFun (G * G') x := by
  funext i
  rcases i with _ | p
  · rfl
  · exact congrFun (blockApply_mul G G' (fun j => x (some (p.1, j)))) p.2

theorem liftFun_one (x : Idx → H) : liftFun (1 : Matrix (Bool ⊕ Bool) (Bool ⊕ Bool) (H →L[ℂ] H)) x
    = x := by
  funext i
  rcases i with _ | p
  · rfl
  · exact congrFun (blockApply_one (fun j => x (some (p.1, j)))) p.2

/-- Block `0` of `W_P W_{P'}`. -/
def blk0 (_P Q P' Q' : H →L[ℂ] H) (h : H) : Bool ⊕ Bool → H
  | .inl false => Q (P' h)
  | .inl true => Q' h
  | .inr _ => 0

theorem shiftFun_shiftFun_zero (P Q P' Q' : H →L[ℂ] H) (x : Idx → H) (j : Bool ⊕ Bool) :
    shiftFun P Q (shiftFun P' Q' x) (some (0, j)) = blk0 P Q P' Q' (x none) j := by
  rcases j with (_ | _) | (_ | _) <;> simp [shiftFun, blk0]

theorem shiftFun_shiftFun_succ (P Q P' Q' : H →L[ℂ] H) (x : Idx → H) (k : ℕ)
    (j : Bool ⊕ Bool) :
    shiftFun P Q (shiftFun P' Q' x) (some (k + 1, j)) = x (some (k, j)) := by
  rcases j with (_ | _) | (_ | _) <;> simp [shiftFun]

/-- The intertwining `Γ W_A W_B = W_B W_A Γ` at the level of functions. -/
theorem liftFun_shiftFun_comm {A B D₁ D₂ : H →L[ℂ] H} (hAB : Commute A B)
    (G : Matrix (Bool ⊕ Bool) (Bool ⊕ Bool) (H →L[ℂ] H))
    (hGu : ∀ h, blockApply G (blk0 A D₁ B D₂ h) = blk0 B D₂ A D₁ h) (x : Idx → H) :
    liftFun G (shiftFun A D₁ (shiftFun B D₂ x)) = shiftFun B D₂ (shiftFun A D₁ (liftFun G x)) := by
  funext i
  rcases i with _ | ⟨_ | k, j⟩
  · simp only [liftFun, shiftFun]
    exact congrArg (fun T : H →L[ℂ] H => T (x none)) hAB.eq
  · simp only [liftFun, shiftFun_shiftFun_zero]
    exact congrFun (hGu (x none)) j
  · simp only [liftFun, shiftFun_shiftFun_succ]

end Space

/-! ## Commuting isometric dilations imply Andô's inequality -/

section DilationToAndo

open KreinBrehmerDefectDilation MvPolynomial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Passage to the limit `r → 1⁻`. -/
theorem andoPair_of_scaled {A B : H →L[ℂ] H}
    (h : ∀ r : ℝ, 0 < r → r < 1 →
      TridiskHomogeneousVonNeumann.AndoPair ((r : ℂ) • A) ((r : ℂ) • B)) :
    TridiskHomogeneousVonNeumann.AndoPair A B := by
  intro s e α β S hS
  set f : ℝ → H →L[ℂ] H :=
    fun r => ∑ t ∈ s, e t • (((r : ℂ) • A) ^ α t * ((r : ℂ) • B) ^ β t) with hf
  have hcont : Continuous f := by
    simp only [hf]
    fun_prop
  have hlim : Tendsto f (𝓝[<] 1) (𝓝 (∑ t ∈ s, e t • (A ^ α t * B ^ β t))) := by
    have := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simpa [hf] using this
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  exact h r hr.1 hr.2 s e α β S hS

theorem comp_pow_of_comp {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {π : K →L[ℂ] H} {V : K →L[ℂ] K} {A : H →L[ℂ] H} (h : π.comp V = A.comp π) (n : ℕ) :
    π.comp (V ^ n) = (A ^ n).comp π := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.comp_assoc, ih, ContinuousLinearMap.comp_assoc, h,
      ContinuousLinearMap.comp_assoc]

/-- **Commuting isometric co-extensions give Andô's inequality.** If `V₁, V₂` are commuting
isometries on a Hilbert space `K`, `ι : H → K`, `π : K → H` are contractions with `π ι = 1`,
and `π V₁ = A π`, `π V₂ = B π`, then `(A, B)` satisfies `AndoPair`. -/
theorem andoPair_of_isometric_dilation {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {A B : H →L[ℂ] H} (V₁ V₂ : K →L[ℂ] K)
    (π : K →L[ℂ] H) (ι : H →L[ℂ] K) (hπ : ‖π‖ ≤ 1) (hι : ‖ι‖ ≤ 1)
    (hπι : π.comp ι = ContinuousLinearMap.id ℂ H)
    (h₁ : π.comp V₁ = A.comp π) (h₂ : π.comp V₂ = B.comp π) (hV : Commute V₁ V₂)
    (hV₁ : star V₁ * V₁ = 1) (hV₂ : star V₂ * V₂ = 1) :
    TridiskHomogeneousVonNeumann.AndoPair A B := by
  refine andoPair_of_scaled fun r hr0 hr1 => ?_
  intro s e α β S hS
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 0 (by simp) (by simp))
  set c : ℂ := (r : ℂ)
  have hc : star c = c := by simp [c, Complex.conj_ofReal]
  set V₁' := c • V₁
  set V₂' := c • V₂
  have hV' : Commute V₁' V₂' := (hV.smul_left _).smul_right _
  set T : Fin 2 → K →L[ℂ] K := ![V₁', V₂']
  have hT := pairwiseCommute_pair hV'
  have hnormV : ∀ V : K →L[ℂ] K, star V * V = 1 → ‖V‖ ≤ 1 := by
    intro V hVV
    have h := CStarRing.norm_star_mul_self (x := V)
    rw [hVV] at h
    have h1 : ‖(1 : K →L[ℂ] K)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg V]
  have hnorm : ∀ V : K →L[ℂ] K, star V * V = 1 → ‖c • V‖ < 1 := by
    intro V hVV
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    nlinarith [hnormV V hVV, norm_nonneg V]
  have hT1 : ∀ i, ‖T i‖ < 1 := by
    intro i; fin_cases i
    · exact hnorm V₁ hV₁
    · exact hnorm V₂ hV₂
  -- the Brehmer defect is `(1 - r²)² ≥ 0`
  have hs1 : star V₁' * V₁' = (c * c) • 1 := by
    simp only [V₁', star_smul, hc, smul_mul_smul_comm, hV₁]
  have hs2 : star V₂' * V₂' = (c * c) • 1 := by
    simp only [V₂', star_smul, hc, smul_mul_smul_comm, hV₂]
  have hs12 : star (V₁' * V₂') * (V₁' * V₂') = (c * c * (c * c)) • 1 := by
    rw [star_mul, show star V₂' * star V₁' * (V₁' * V₂') = star V₂' * (star V₁' * V₁') * V₂' by
      simp only [mul_assoc], hs1]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, hs2, smul_smul]
  have hΔ : 0 ≤ brehmerDefect T := by
    rw [brehmerDefect_pair hV', hs1, hs2, hs12]
    have e1 : (1 : K →L[ℂ] K) - (c * c) • 1 - (c * c) • 1 + (c * c * (c * c)) • 1
        = ((1 - c * c) * (1 - c * c)) • (1 : K →L[ℂ] K) := by module
    have e2 : ((1 - c * c) * (1 - c * c)) • (1 : K →L[ℂ] K)
        = star ((1 - c * c) • (1 : K →L[ℂ] K)) * ((1 - c * c) • 1) := by
      rw [star_smul, star_one, smul_mul_smul_comm, one_mul, star_sub, star_one, star_mul, hc]
    rw [e1, e2]
    exact star_mul_self_nonneg _
  -- the polynomial
  set p : MvPolynomial (Fin 2) ℂ := ∑ t ∈ s, C (e t) * X 0 ^ α t * X 1 ^ β t
  set Y : K →L[ℂ] K := ∑ t ∈ s, e t • (V₁' ^ α t * V₂' ^ β t) with hY
  have hYp : Y = opEval T p := by
    rw [opEval_eq hT]
    simp only [p, map_sum, map_mul, map_pow, opEvalHom_X, hY]
    refine sum_congr rfl fun t _ => ?_
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def, smul_mul_assoc]
    rfl
  have hYS : ‖Y‖ ≤ S := by
    rw [hYp]
    refine norm_opEval_le_of_brehmerDefect_nonneg_of_norm_lt_one hT hT1 hΔ p (fun z hz => ?_)
    have := hS (z 0) (z 1) (hz 0).le (hz 1).le
    simpa [p] using this
  -- compression
  have hπ₁ : π.comp V₁' = (c • A).comp π := by
    rw [ContinuousLinearMap.comp_smul, h₁, ContinuousLinearMap.smul_comp]
  have hπ₂ : π.comp V₂' = (c • B).comp π := by
    rw [ContinuousLinearMap.comp_smul, h₂, ContinuousLinearMap.smul_comp]
  have hcomp : ∀ h : H, (∑ t ∈ s, e t • ((c • A) ^ α t * (c • B) ^ β t)) h = π (Y (ι h)) := by
    intro h
    simp only [hY, sum_apply, smul_apply, map_sum, map_smul,
      mul_apply_eq_comp]
    refine sum_congr rfl fun t _ => ?_
    congr 1
    have e1 := congrArg (fun F : K →L[ℂ] H => F ((V₂' ^ β t) (ι h))) (comp_pow_of_comp hπ₁ (α t))
    have e2 := congrArg (fun F : K →L[ℂ] H => F (ι h)) (comp_pow_of_comp hπ₂ (β t))
    have e3 := congrArg (fun F : H →L[ℂ] H => F h) hπι
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2 e3
    rw [e1, e2, e3]
  refine ContinuousLinearMap.opNorm_le_bound _ hS0 fun h => ?_
  rw [hcomp]
  calc ‖π (Y (ι h))‖ ≤ ‖π‖ * ‖Y (ι h)‖ := π.le_opNorm _
    _ ≤ 1 * (‖Y‖ * ‖ι h‖) := by
        gcongr
        exact Y.le_opNorm _
    _ ≤ 1 * (S * (‖ι‖ * ‖h‖)) := by
        gcongr
        exact ι.le_opNorm _
    _ ≤ S * ‖h‖ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg h]) hS0

end DilationToAndo

/-! ## The Andô construction -/

section Construction

open KreinBrehmerDefectDilation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem star_mul_self_eq_one_of_norm {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (u : K →L[ℂ] K) (h : ∀ x, ‖u x‖ = ‖x‖) : star u * u = 1 := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self u).1 h

/-- The coordinate projection `ℓ²(Idx; H) → H` onto the `none` coordinate. -/
noncomputable def projH : Dil H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => x none
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by rw [one_mul]; exact lp.norm_apply_le_norm two_ne_zero x none)

/-- The embedding `H → ℓ²(Idx; H)` into the `none` coordinate. -/
noncomputable def inclH : H →L[ℂ] Dil H :=
  LinearMap.mkContinuous
    { toFun := fun h => lp.single 2 none h
      map_add' := fun h k => lp.single_add (E := fun _ : Idx => H) 2 none h k
      map_smul' := fun c h => by rw [RingHom.id_apply]; exact lp.single_smul (E := fun _ : Idx => H) 2 none c h }
    1 (fun h => by rw [one_mul]; exact (lp.norm_single (E := fun _ : Idx => H) (by norm_num) none h).le)

theorem norm_projH_le : ‖(projH : Dil H →L[ℂ] H)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_inclH_le : ‖(inclH : H →L[ℂ] Dil H)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem projH_comp_inclH : (projH : Dil H →L[ℂ] H).comp inclH = ContinuousLinearMap.id ℂ H :=
  ContinuousLinearMap.ext fun h => lp.single_apply_self (E := fun _ : Idx => H) 2 none h

/-- **Andô's dilation from a unitary coupling.** If `A, B` commute,
`‖A h‖² + ‖D₁ h‖² = ‖h‖² = ‖B h‖² + ‖D₂ h‖²`, and a unitary operator matrix `G` on `H⁴`
maps `(D₁ B h, D₂ h, 0, 0)` to `(D₂ A h, D₁ h, 0, 0)`, then `V₁ = Γ W_A`, `V₂ = W_B Γ^*` are
commuting isometric co-extensions of `(A, B)` and `AndoPair A B` holds. -/
theorem andoPair_of_unitary_coupling {A B D₁ D₂ : H →L[ℂ] H} (hAB : Commute A B)
    (h₁ : ∀ h, ‖A h‖ ^ 2 + ‖D₁ h‖ ^ 2 = ‖h‖ ^ 2) (h₂ : ∀ h, ‖B h‖ ^ 2 + ‖D₂ h‖ ^ 2 = ‖h‖ ^ 2)
    (G : Matrix (Bool ⊕ Bool) (Bool ⊕ Bool) (H →L[ℂ] H)) (hG : Gᴴ * G = 1) (hG' : G * Gᴴ = 1)
    (hGu : ∀ h, blockApply G (blk0 A D₁ B D₂ h) = blk0 B D₂ A D₁ h) :
    TridiskHomogeneousVonNeumann.AndoPair A B := by
  have hGH : (Gᴴ)ᴴ * Gᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
  let W₁ : Dil H →L[ℂ] Dil H :=
    isoOfFun (shiftLin A D₁) (fun x => hasSum_shiftFun A D₁ h₁ (hasSum_norm_sq x))
  let W₂ : Dil H →L[ℂ] Dil H :=
    isoOfFun (shiftLin B D₂) (fun x => hasSum_shiftFun B D₂ h₂ (hasSum_norm_sq x))
  let Γ : Dil H →L[ℂ] Dil H :=
    isoOfFun (liftLin G) (fun x => hasSum_liftFun G hG (hasSum_norm_sq x))
  let Γ' : Dil H →L[ℂ] Dil H :=
    isoOfFun (liftLin Gᴴ) (fun x => hasSum_liftFun Gᴴ hGH (hasSum_norm_sq x))
  have hΓΓ' : Γ * Γ' = 1 := by
    refine ContinuousLinearMap.ext fun x => lp.ext ?_
    change liftFun G (liftFun Gᴴ x) = x
    rw [liftFun_liftFun, hG', liftFun_one]
  have hΓ'Γ : Γ' * Γ = 1 := by
    refine ContinuousLinearMap.ext fun x => lp.ext ?_
    change liftFun Gᴴ (liftFun G x) = x
    rw [liftFun_liftFun, hG, liftFun_one]
  have hcomm : Γ * W₁ * W₂ = W₂ * W₁ * Γ := by
    refine ContinuousLinearMap.ext fun x => lp.ext ?_
    change liftFun G (shiftFun A D₁ (shiftFun B D₂ x))
      = shiftFun B D₂ (shiftFun A D₁ (liftFun G x))
    exact liftFun_shiftFun_comm hAB G hGu x
  have hV : Commute (Γ * W₁) (W₂ * Γ') := by
    have e1 : Γ * W₁ * (W₂ * Γ') = W₂ * W₁ := by
      calc Γ * W₁ * (W₂ * Γ') = (Γ * W₁ * W₂) * Γ' := by simp only [mul_assoc]
        _ = W₂ * W₁ * (Γ * Γ') := by rw [hcomm]; simp only [mul_assoc]
        _ = W₂ * W₁ := by rw [hΓΓ', mul_one]
    have e2 : W₂ * Γ' * (Γ * W₁) = W₂ * W₁ := by
      calc W₂ * Γ' * (Γ * W₁) = W₂ * (Γ' * Γ) * W₁ := by simp only [mul_assoc]
        _ = W₂ * W₁ := by rw [hΓ'Γ, mul_one]
    exact e1.trans e2.symm
  have nW₁ : ∀ x, ‖W₁ x‖ = ‖x‖ := fun x => norm_isoOfFun (shiftLin A D₁) _ x
  have nW₂ : ∀ x, ‖W₂ x‖ = ‖x‖ := fun x => norm_isoOfFun (shiftLin B D₂) _ x
  have nΓ : ∀ x, ‖Γ x‖ = ‖x‖ := fun x => norm_isoOfFun (liftLin G) _ x
  have nΓ' : ∀ x, ‖Γ' x‖ = ‖x‖ := fun x => norm_isoOfFun (liftLin Gᴴ) _ x
  have hV₁ : star (Γ * W₁) * (Γ * W₁) = 1 := star_mul_self_eq_one_of_norm _ fun x => by
    change ‖Γ (W₁ x)‖ = ‖x‖
    rw [nΓ, nW₁]
  have hV₂ : star (W₂ * Γ') * (W₂ * Γ') = 1 := star_mul_self_eq_one_of_norm _ fun x => by
    change ‖W₂ (Γ' x)‖ = ‖x‖
    rw [nW₂, nΓ']
  refine andoPair_of_isometric_dilation (Γ * W₁) (W₂ * Γ') projH inclH norm_projH_le
    norm_inclH_le projH_comp_inclH ?_ ?_ hV hV₁ hV₂
  · exact ContinuousLinearMap.ext fun x => rfl
  · exact ContinuousLinearMap.ext fun x => rfl

/-- The defect operator `D_A = (1 - A^*A)^{1/2}`. -/
noncomputable def defectOp (A : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt (1 - star A * A)

theorem star_defectOp_mul {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) :
    star (defectOp A) * defectOp A = 1 - star A * A := by
  rw [defectOp, (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,
    CFC.sqrt_mul_sqrt_self _ (one_sub_star_mul_self_nonneg hA)]

theorem norm_sq_add_norm_sq_defectOp {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) (h : H) :
    ‖A h‖ ^ 2 + ‖defectOp A h‖ ^ 2 = ‖h‖ ^ 2 := by
  have key : star A * A + star (defectOp A) * defectOp A = 1 := by
    rw [star_defectOp_mul hA]; abel
  rw [A.apply_norm_sq_eq_inner_adjoint_left, (defectOp A).apply_norm_sq_eq_inner_adjoint_left,
    ← map_add, ← inner_add_left, ← add_apply]
  have : ContinuousLinearMap.adjoint A ∘L A
      + ContinuousLinearMap.adjoint (defectOp A) ∘L defectOp A = 1 := by
    simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using key
  rw [this, one_apply_eq_self, inner_self_eq_norm_sq]

/-- A column `(X, Y)ᵀ` of operators. -/
def colMat (X Y : H →L[ℂ] H) : Matrix Bool Unit (H →L[ℂ] H) := Matrix.of fun b _ => cond b Y X

theorem colMat_gram (X Y : H →L[ℂ] H) :
    (colMat X Y)ᴴ * colMat X Y = Matrix.of fun _ _ => star X * X + star Y * Y := by
  ext i j
  simp only [colMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool,
    Matrix.of_apply, Bool.cond_true, Bool.cond_false]
  exact add_comm _ _

theorem blk0_inl (P Q P' Q' : H →L[ℂ] H) (h : H) (b : Bool) :
    blk0 P Q P' Q' h (.inl b) = colMat (Q * P') Q' b () h := by
  cases b <;> rfl

theorem blk0_inr (P Q P' Q' : H →L[ℂ] H) (h : H) (b : Bool) :
    blk0 P Q P' Q' h (.inr b) = 0 := rfl

theorem sum_mat_col (X : Matrix Bool Bool (H →L[ℂ] H)) (Y : Matrix Bool Unit (H →L[ℂ] H))
    (b : Bool) (h : H) : ∑ b', X b b' (Y b' () h) = (X * Y) b () h := by
  rw [Matrix.mul_apply, sum_apply]
  rfl

/-- **Andô's inequality for commuting strict contractions.** -/
theorem andoPair_of_norm_lt_one {A B : H →L[ℂ] H} (hAB : Commute A B) (hA : ‖A‖ < 1)
    (hB : ‖B‖ < 1) : TridiskHomogeneousVonNeumann.AndoPair A B := by
  set D₁ := defectOp A
  set D₂ := defectOp B
  have hD₁ := star_defectOp_mul hA.le
  have hD₂ := star_defectOp_mul hB.le
  -- the common Gram operator `M = 1 - (AB)^*(AB)` is invertible
  set t := star (A * B) * (A * B) with ht_def
  have ht : ‖t‖ < 1 := by
    rw [ht_def, CStarRing.norm_star_mul_self]
    have h1 : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := norm_mul_le _ _
    have h2 : ‖A‖ * ‖B‖ < 1 := by nlinarith [norm_nonneg A, norm_nonneg B]
    nlinarith [norm_nonneg (A * B)]
  set M₀ := 1 - t with hM₀
  set N₀ : H →L[ℂ] H := ↑((Units.oneSub t ht)⁻¹) with hN₀
  have hNM : N₀ * M₀ = 1 := by
    rw [hN₀, hM₀, ← Units.val_oneSub t ht, Units.inv_mul]
  have hMN : M₀ * N₀ = 1 := by
    rw [hN₀, hM₀, ← Units.val_oneSub t ht, Units.mul_inv]
  have hMstar : star M₀ = M₀ := by
    rw [hM₀, ht_def, star_sub, star_one, star_mul, star_star]
  have hNstar : star N₀ = N₀ := by
    have h1 : star N₀ * M₀ = 1 := by
      conv_lhs => rw [← hMstar]
      rw [← star_mul, hMN, star_one]
    calc star N₀ = star N₀ * (M₀ * N₀) := by rw [hMN, mul_one]
      _ = (star N₀ * M₀) * N₀ := by rw [mul_assoc]
      _ = N₀ := by rw [h1, one_mul]
  have g₁ : star (D₁ * B) * (D₁ * B) + star D₂ * D₂ = M₀ := by
    rw [star_mul, show star B * star D₁ * (D₁ * B) = star B * (star D₁ * D₁) * B by
      simp only [mul_assoc], hD₁, hD₂, hM₀, ht_def, star_mul]
    noncomm_ring
  have g₂ : star (D₂ * A) * (D₂ * A) + star D₁ * D₁ = M₀ := by
    rw [star_mul, show star A * star D₂ * (D₂ * A) = star A * (star D₂ * D₂) * A by
      simp only [mul_assoc], hD₁, hD₂, hM₀, ht_def, hAB.eq, star_mul]
    noncomm_ring
  -- the partial isometry `U = u' M⁻¹ u^*`
  set u := colMat (D₁ * B) D₂
  set u' := colMat (D₂ * A) D₁
  set Mm : Matrix Unit Unit (H →L[ℂ] H) := Matrix.of fun _ _ => M₀
  set Nm : Matrix Unit Unit (H →L[ℂ] H) := Matrix.of fun _ _ => N₀
  have hu : uᴴ * u = Mm := by rw [colMat_gram, g₁]
  have hu' : u'ᴴ * u' = Mm := by rw [colMat_gram, g₂]
  have hNMm : Nm * Mm = 1 := by
    ext i j; simp [Nm, Mm, Matrix.mul_apply, hNM]
  have hNm : Nmᴴ = Nm := by
    ext i j; simp [Nm, Matrix.conjTranspose_apply, hNstar]
  set U := u' * Nm * uᴴ with hU
  have hUu : U * u = u' := by
    rw [hU, Matrix.mul_assoc, hu, Matrix.mul_assoc, hNMm, Matrix.mul_one]
  have hUH : Uᴴ = u * Nm * u'ᴴ := by
    rw [hU, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hNm, ← Matrix.mul_assoc]
  have hUUu : Uᴴ * U * u = u := by
    rw [Matrix.mul_assoc, hUu, hUH, Matrix.mul_assoc, hu', Matrix.mul_assoc, hNMm,
      Matrix.mul_one]
  have hpi : U * Uᴴ * U = U := by
    have a1 : ∀ {k : Type} (X : Matrix Unit k (H →L[ℂ] H)), uᴴ * (u * X) = Mm * X := by
      intro k X; rw [← Matrix.mul_assoc, hu]
    have a2 : ∀ {k : Type} (X : Matrix Unit k (H →L[ℂ] H)), u'ᴴ * (u' * X) = Mm * X := by
      intro k X; rw [← Matrix.mul_assoc, hu']
    have a3 : ∀ {k : Type} (X : Matrix Unit k (H →L[ℂ] H)), Nm * (Mm * X) = X := by
      intro k X; rw [← Matrix.mul_assoc, hNMm, Matrix.one_mul]
    rw [hUH, hU]
    simp only [Matrix.mul_assoc, a1, a2, a3]
  -- Halmos's unitary and the coupling identity
  set G := halmosUnitary U
  have hGu : ∀ h, blockApply G (blk0 A D₁ B D₂ h) = blk0 B D₂ A D₁ h := by
    intro h
    funext i
    rcases i with b | b
    · simp only [blockApply, Fintype.sum_sum_type, G, halmosUnitary, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, blk0_inr, map_zero, sum_const_zero, add_zero, blk0_inl]
      rw [sum_mat_col, hUu]
    · simp only [blockApply, Fintype.sum_sum_type, G, halmosUnitary, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, blk0_inr, map_zero, sum_const_zero, add_zero, blk0_inl]
      rw [sum_mat_col, Matrix.sub_mul, Matrix.one_mul, hUUu, sub_self]
      rfl
  exact andoPair_of_unitary_coupling hAB (norm_sq_add_norm_sq_defectOp hA.le)
    (norm_sq_add_norm_sq_defectOp hB.le) G (halmosUnitary_conjTranspose_mul hpi)
    (halmosUnitary_mul_conjTranspose hpi) hGu

/-- **Andô's inequality** (Andô 1963). For commuting contractions `A, B` on any complex
Hilbert space, `‖q(A, B)‖ ≤ sup_{D̄²} |q|` for every polynomial `q`; i.e. the hypothesis
`TridiskHomogeneousVonNeumann.AndoPair` holds for every commuting pair of contractions. -/
theorem andoPair {A B : H →L[ℂ] H} (hAB : Commute A B) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    TridiskHomogeneousVonNeumann.AndoPair A B := by
  refine andoPair_of_scaled fun r hr0 hr1 => ?_
  have hnorm : ∀ X : H →L[ℂ] H, ‖X‖ ≤ 1 → ‖(r : ℂ) • X‖ < 1 := fun X hX => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    nlinarith [norm_nonneg X]
  exact andoPair_of_norm_lt_one ((hAB.smul_left _).smul_right _) (hnorm A hA) (hnorm B hB)

end Construction

/-! ## Unconditional homogeneous tridisk inequality -/

section Tridisk

open TridiskHomogeneousVonNeumann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Homogeneous von Neumann inequality on the tridisk**, unconditional: for commuting
contractions `T₁, T₂, T₃` on any complex Hilbert space and every homogeneous polynomial `p`
of degree `n ≥ 1`, `‖p(T)‖ ≤ tridiskConstant · sup_{D̄³} |p|`, with
`tridiskConstant = 22951233041/2^30 < 21.38`. The Andô hypotheses of
`norm_triOp_le_of_ando` are discharged by `andoPair`. -/
theorem norm_triOp_le {T₁ T₂ T₃ : E →L[ℂ] E} (h₁ : ‖T₁‖ ≤ 1) (h₂ : ‖T₂‖ ≤ 1)
    (h₃ : ‖T₃‖ ≤ 1) (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃)
    {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℕ → ℂ) (hc : ∀ k₁ k₂, n < k₁ + k₂ → c k₁ k₂ = 0) {S : ℝ}
    (hS : ∀ w₁ w₂ w₃ : ℂ, ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 → ‖w₃‖ ≤ 1 → ‖triSum c n w₁ w₂ w₃‖ ≤ S) :
    ‖triOp c n T₁ T₂ T₃‖ ≤ tridiskConstant * S :=
  norm_triOp_le_of_ando h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ (andoPair h₁₂ h₁ h₂) (andoPair h₁₃ h₁ h₃)
    (andoPair h₂₃ h₂ h₃) hn c hc hS

/-- The same bound with the numerical constant `21.38`. -/
theorem norm_triOp_le_numeric {T₁ T₂ T₃ : E →L[ℂ] E} (h₁ : ‖T₁‖ ≤ 1) (h₂ : ‖T₂‖ ≤ 1)
    (h₃ : ‖T₃‖ ≤ 1) (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃)
    {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℕ → ℂ) (hc : ∀ k₁ k₂, n < k₁ + k₂ → c k₁ k₂ = 0) {S : ℝ}
    (hS : ∀ w₁ w₂ w₃ : ℂ, ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 → ‖w₃‖ ≤ 1 → ‖triSum c n w₁ w₂ w₃‖ ≤ S) :
    ‖triOp c n T₁ T₂ T₃‖ ≤ 21.38 * S := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 0 0 (by simp) (by simp) (by simp))
  calc ‖triOp c n T₁ T₂ T₃‖ ≤ tridiskConstant * S :=
        norm_triOp_le h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hn c hc hS
    _ ≤ 21.38 * S := mul_le_mul_of_nonneg_right tridiskConstant_lt.le hS0

end Tridisk

end OperatorTheoryNotes.AndoDilationTheorem
