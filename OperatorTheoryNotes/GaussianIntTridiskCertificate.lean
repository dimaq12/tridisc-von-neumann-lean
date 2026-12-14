import Mathlib
import OperatorTheoryNotes.PolydiskSchurAglerAndHolbrook
import OperatorTheoryNotes.HolbrookDeformedQuadratic

/-!
# Integer certificates for lower bounds on the tridisc von Neumann constant

This file provides a reusable verifier, over `ℤ` and the Gaussian integers `ℤ[i]`, for lower
bounds `C(3) ≥ r` on the tridisc von Neumann constant `vonNeumannConstant 3`
(`PolydiskSchurAglerAndHolbrook`).  A certificate consists of

* a homogeneous polynomial `p` of degree `D` in three variables with Gaussian-rational
  coefficients, given through the coefficient list of `q(u, v) = p(u, v, 1)` in the flat
  index `n = K a + b ↔ u^a v^b` (`K = 2D + 1`);
* an integer sum-of-squares certificate on the two-torus: weights `w_k ∈ ℕ` and Gaussian-integer
  polynomials `h_k`, such that the Laurent polynomial
  `A - B |q|² - Σ_k w_k |h_k|²` has a constant term dominating the `ℓ¹` norm of the other
  coefficients.  The identity is checked by **Kronecker substitution**: all polynomials are
  evaluated at one huge integer `x` (a power of two) and the resulting integer is expanded in
  balanced base `x`; uniqueness of such expansions (`eq_ofList_of_eval_eq`) together with an
  explicit `ℓ¹` bound on all coefficients (`abs_coeff_ofList_mul_le`) turns one integer identity
  into the polynomial identity.  Products of polynomials in two variables are handled through
  the box condition `n % K ≤ D` on supports (`evTorus_mul`);
* three commuting contractions realised as *graded* operators on
  `ℂ^{(D+1) w} = ⊕_{k ≤ D} ℂ^w` mapping level `k` to level `k + 1` by `w × w` blocks with
  Gaussian-integer entries over a common level denominator (`gradedOp`).  Commutation is a
  family of `w × w` integer identities (`gradedOp_commute`); contractivity follows from integer
  Hermitian factorisations `c (s² - B̃ᴴ B̃) = Σ_r d_r v_r v_rᴴ`, `d_r ≥ 0`
  (`isContraction_gradedOp`); `p(T) e₀` is computed level by level (`polyEval_triPoly_mulVec`).

All checks reduce to `decide` on Boolean or decidable statements about integer lists, so that
the kernel evaluates them with (GMP-accelerated) natural-number literal arithmetic.  The
graded-model/SDP method producing such data numerically is that of Hartz and Wang
[M. Hartz, Y. Wang, *On the Schur–Agler norm*, arXiv:2602.14047 (2026)].
-/

namespace OperatorTheoryNotes
namespace GaussianIntTridiskCertificate

open Polynomial Complex
open scoped ComplexConjugate ComplexOrder

/-! ### Integer coefficient lists and Kronecker substitution -/

/-- Horner evaluation `c₀ + c₁ x + c₂ x² + ⋯` of a coefficient list. -/
def hornerAsc (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c + x * hornerAsc x cs

/-- Accumulating Horner evaluation: `hornerRev x a [c₀, …, cₘ] = a xᵐ⁺¹ + c₀ xᵐ + ⋯ + cₘ`. -/
def hornerRev (x : ℤ) : ℤ → List ℤ → ℤ
  | a, [] => a
  | a, c :: cs => hornerRev x (a * x + c) cs

/-- Sum of the absolute values of the entries of a list. -/
def absSum : List ℤ → ℕ
  | [] => 0
  | c :: cs => c.natAbs + absSum cs

/-- The polynomial with coefficient list `l`. -/
noncomputable def ofList : List ℤ → ℤ[X]
  | [] => 0
  | c :: cs => C c + X * ofList cs

@[simp] theorem ofList_nil : ofList [] = 0 := rfl

@[simp] theorem ofList_cons (c : ℤ) (cs : List ℤ) : ofList (c :: cs) = C c + X * ofList cs :=
  rfl

theorem eval_ofList (x : ℤ) (l : List ℤ) : (ofList l).eval x = hornerAsc x l := by
  induction l with
  | nil => simp [hornerAsc]
  | cons c cs ih => simp [hornerAsc, ih]

theorem coeff_ofList (l : List ℤ) (n : ℕ) : (ofList l).coeff n = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp
  | cons c cs ih =>
    cases n with
    | zero => simp
    | succ n => rw [ofList_cons, coeff_add, coeff_C, coeff_X_mul, ih]; simp

theorem hornerAsc_append (x : ℤ) (a b : List ℤ) :
    hornerAsc x (a ++ b) = hornerAsc x a + x ^ a.length * hornerAsc x b := by
  induction a with
  | nil => simp [hornerAsc]
  | cons c cs ih => simp only [List.cons_append, hornerAsc, ih, List.length_cons]; ring

theorem hornerRev_eq (x a : ℤ) (l : List ℤ) :
    hornerRev x a l = a * x ^ l.length + hornerAsc x l.reverse := by
  induction l generalizing a with
  | nil => simp [hornerRev, hornerAsc]
  | cons c cs ih =>
    simp only [hornerRev, ih, List.length_cons, List.reverse_cons, hornerAsc_append,
      List.length_reverse, hornerAsc]
    ring

theorem absSum_reverse (l : List ℤ) : absSum l.reverse = absSum l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    have h : ∀ a b : List ℤ, absSum (a ++ b) = absSum a + absSum b := by
      intro a b; induction a with
      | nil => simp [absSum]
      | cons d ds ihd => simp only [List.cons_append, absSum, ihd]; omega
    simp only [List.reverse_cons, h, ih, absSum]; omega

theorem abs_getD_le_absSum (l : List ℤ) (n : ℕ) : |l.getD n 0| ≤ (absSum l : ℤ) := by
  induction l generalizing n with
  | nil => simp [absSum]
  | cons c cs ih =>
    cases n with
    | zero =>
      simp only [List.getD_cons_zero, absSum, Nat.cast_add, Int.natCast_natAbs]
      have := Int.natCast_nonneg (absSum cs); linarith
    | succ n =>
      simp only [List.getD_cons_succ, absSum, Nat.cast_add, Int.natCast_natAbs]
      have := ih n; have := abs_nonneg c; linarith

theorem abs_coeff_ofList_le (l : List ℤ) (n : ℕ) : |(ofList l).coeff n| ≤ (absSum l : ℤ) := by
  rw [coeff_ofList]; exact abs_getD_le_absSum l n

/-- `ℓ¹` bound for the coefficients of a product. -/
theorem abs_coeff_ofList_mul_le' (a : List ℤ) (q : ℤ[X]) (Bq : ℤ)
    (hq : ∀ m, |q.coeff m| ≤ Bq) (n : ℕ) :
    |(ofList a * q).coeff n| ≤ (absSum a : ℤ) * Bq := by
  have hB : 0 ≤ Bq := (abs_nonneg _).trans (hq 0)
  induction a generalizing n with
  | nil => simp [absSum]
  | cons c cs ih =>
    rw [ofList_cons, add_mul, mul_assoc, coeff_add, coeff_C_mul]
    have h1 : |c * q.coeff n| ≤ (c.natAbs : ℤ) * Bq := by
      rw [abs_mul, Int.natCast_natAbs]
      exact mul_le_mul_of_nonneg_left (hq n) (abs_nonneg c)
    have h2 : |(X * (ofList cs * q)).coeff n| ≤ (absSum cs : ℤ) * Bq := by
      cases n with
      | zero => simp only [coeff_X_mul_zero, abs_zero]; positivity
      | succ n => rw [coeff_X_mul]; exact ih n
    calc |c * q.coeff n + (X * (ofList cs * q)).coeff n|
        ≤ |c * q.coeff n| + |(X * (ofList cs * q)).coeff n| := abs_add_le _ _
      _ ≤ (c.natAbs : ℤ) * Bq + (absSum cs : ℤ) * Bq := add_le_add h1 h2
      _ = (absSum (c :: cs) : ℤ) * Bq := by simp only [absSum, Nat.cast_add]; ring

theorem abs_coeff_ofList_mul_le (a b : List ℤ) (n : ℕ) :
    |(ofList a * ofList b).coeff n| ≤ (absSum a : ℤ) * absSum b :=
  abs_coeff_ofList_mul_le' a _ _ (abs_coeff_ofList_le b) n

/-- **Kronecker uniqueness.**  An integer polynomial whose coefficients are smaller than `x / 2`
in absolute value and which vanishes at `x` is zero. -/
theorem eq_zero_of_eval_eq_zero {x : ℤ} (hx : 0 < x) :
    ∀ (N : ℕ) (p : ℤ[X]), p.natDegree < N → (∀ n, 2 * |p.coeff n| < x) → p.eval x = 0 →
      p = 0 := by
  intro N
  induction N with
  | zero => intro p hp; omega
  | succ N ih =>
    intro p hdeg hb hev
    have hsplit := divX_mul_X_add p
    have hev' : (divX p).eval x * x + p.coeff 0 = 0 := by
      have := congrArg (eval x) hsplit
      simpa [hev] using this
    have hdvd : x ∣ p.coeff 0 := ⟨-(divX p).eval x, by linarith⟩
    have h0 : p.coeff 0 = 0 := by
      have hb0 := hb 0
      have habs : |p.coeff 0| < x := by linarith [abs_nonneg (p.coeff 0)]
      exact Int.eq_zero_of_abs_lt_dvd hdvd habs
    have hdiv : (divX p).eval x = 0 := by
      rw [h0, add_zero] at hev'
      exact (mul_eq_zero.mp hev').resolve_right hx.ne'
    by_cases hd : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hd, h0, map_zero]
    · have hdX : (divX p).natDegree < N := by
        rw [natDegree_divX_eq_natDegree_tsub_one]; omega
      have hz := ih (divX p) hdX (fun n => by rw [coeff_divX]; exact hb (n + 1)) hdiv
      rw [← hsplit, hz, h0]; simp

theorem natDegree_ofList_lt (l : List ℤ) : (ofList l).natDegree < l.length + 1 := by
  rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_ofList, List.getD_eq_default]
  exact_mod_cast hN.le

/-- A polynomial with small coefficients is determined by its value at `x`. -/
theorem eq_ofList_of_eval_eq {x : ℤ} (hx : 0 < x) (p : ℤ[X]) (r : List ℤ) (β : ℤ)
    (hp : ∀ n, |p.coeff n| ≤ β) (hr : ∀ c ∈ r, 2 * (β + |c|) < x) (hβ : 2 * β < x)
    (hev : p.eval x = hornerAsc x r) : p = ofList r := by
  have key := eq_zero_of_eval_eq_zero hx (max p.natDegree r.length + 1) (p - ofList r)
    (by
      calc (p - ofList r).natDegree ≤ max p.natDegree (ofList r).natDegree :=
            natDegree_sub_le _ _
        _ < max p.natDegree r.length + 1 := by
            have := natDegree_ofList_lt r; omega)
    (fun n => by
      rw [coeff_sub, coeff_ofList]
      by_cases hn : n < r.length
      · have hm : r.getD n 0 ∈ r := by
          rw [List.getD_eq_getElem _ _ hn]; exact List.getElem_mem hn
        have := hr _ hm
        calc 2 * |p.coeff n - r.getD n 0| ≤ 2 * (|p.coeff n| + |r.getD n 0|) := by
              have := abs_sub (p.coeff n) (r.getD n 0); linarith
          _ < x := by linarith [hp n]
      · rw [List.getD_eq_default _ _ (by omega), sub_zero]
        linarith [hp n])
    (by rw [eval_sub, hev, eval_ofList, sub_self])
  exact sub_eq_zero.mp key

/-! ### Evaluation on the two-torus in the flat index `n = K a + b` -/

/-- The monomial `u^{n / K} v^{n % K}`. -/
noncomputable def mono (K : ℕ) (u v : ℂ) (n : ℕ) : ℂ := u ^ (n / K) * v ^ (n % K)

/-- Evaluation of an integer polynomial in the flat index: `Σₙ pₙ u^{n / K} v^{n % K}`. -/
noncomputable def evTorus (K : ℕ) (u v : ℂ) : ℤ[X] →+ ℂ where
  toFun p := p.sum fun n a => (a : ℂ) * mono K u v n
  map_zero' := by simp
  map_add' p q := sum_add_index p q _ (by simp) (by intros; push_cast; ring)

theorem evTorus_apply (K : ℕ) (u v : ℂ) (p : ℤ[X]) :
    evTorus K u v p = ∑ n ∈ p.support, (p.coeff n : ℂ) * mono K u v n := rfl

theorem evTorus_monomial (K : ℕ) (u v : ℂ) (n : ℕ) (a : ℤ) :
    evTorus K u v (monomial n a) = a * mono K u v n := by
  show (monomial n a).sum (fun n a => (a : ℂ) * mono K u v n) = _
  exact sum_monomial_index a _ (by simp)

theorem evTorus_C_mul (K : ℕ) (u v : ℂ) (c : ℤ) (p : ℤ[X]) :
    evTorus K u v (C c * p) = c * evTorus K u v p := by
  show (C c * p).sum (fun n a => (a : ℂ) * mono K u v n) =
    (c : ℂ) * p.sum (fun n a => (a : ℂ) * mono K u v n)
  rw [C_mul', sum_smul_index _ _ _ (by simp), Polynomial.sum_def, Polynomial.sum_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast; ring

theorem evTorus_X_pow (K : ℕ) (u v : ℂ) (n : ℕ) : evTorus K u v (X ^ n) = mono K u v n := by
  rw [← monomial_one_right_eq_X_pow, evTorus_monomial]; simp

theorem evTorus_natCast_mul (K : ℕ) (u v : ℂ) (c : ℕ) (p : ℤ[X]) :
    evTorus K u v ((c : ℤ[X]) * p) = c * evTorus K u v p := by
  have : ((c : ℤ[X])) = C (c : ℤ) := by simp
  rw [this, evTorus_C_mul]; push_cast; ring

/-- No carries: if `i % K, j % K ≤ D` and `2 D < K`, the flat monomials multiply. -/
theorem mono_add {K D : ℕ} (hK : 2 * D < K) (u v : ℂ) {i j : ℕ} (hi : i % K ≤ D)
    (hj : j % K ≤ D) : mono K u v (i + j) = mono K u v i * mono K u v j := by
  have hKpos : 0 < K := by omega
  have hlt : i % K + j % K < K := by omega
  have hmod : (i + j) % K = i % K + j % K := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]
  have hdiv : (i + j) / K = i / K + j / K := by
    have h1 := Nat.div_add_mod i K
    have h2 := Nat.div_add_mod j K
    have h3 : i + j = (i % K + j % K) + K * (i / K + j / K) := by rw [Nat.mul_add]; omega
    rw [h3, Nat.add_mul_div_left _ _ hKpos, Nat.div_eq_of_lt hlt, zero_add]
  simp only [mono, hmod, hdiv, pow_add]; ring

/-- Multiplicativity of `evTorus` on polynomials supported in the box `n % K ≤ D`. -/
theorem evTorus_mul {K D : ℕ} (hK : 2 * D < K) (u v : ℂ) (p q : ℤ[X])
    (hp : ∀ n ∈ p.support, n % K ≤ D) (hq : ∀ n ∈ q.support, n % K ≤ D) :
    evTorus K u v (p * q) = evTorus K u v p * evTorus K u v q := by
  rw [mul_eq_sum_sum, map_sum, evTorus_apply K u v p, evTorus_apply K u v q, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [evTorus_monomial, mono_add hK u v (hp i hi) (hq j hj)]
  push_cast; ring

/-- Boolean check of the box condition: every nonzero entry at position `i + n` of the list has
`(i + n) % K ≤ D`. -/
def boxOK (K D : ℕ) : ℕ → List ℤ → Bool
  | _, [] => true
  | i, c :: cs => (c == 0 || decide (i % K ≤ D)) && boxOK K D (i + 1) cs

theorem getD_eq_zero_of_boxOK {K D : ℕ} :
    ∀ (l : List ℤ) (i : ℕ), boxOK K D i l = true → ∀ n, D < (i + n) % K → l.getD n 0 = 0
  | [], _, _, n, _ => by simp
  | c :: cs, i, h, n, hn => by
    simp only [boxOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    cases n with
    | zero =>
      simp only [List.getD_cons_zero]
      rcases h.1 with h1 | h1
      · exact h1
      · simp at hn; omega
    | succ n =>
      simp only [List.getD_cons_succ]
      exact getD_eq_zero_of_boxOK cs (i + 1) h.2 n (by rwa [Nat.add_right_comm, Nat.add_assoc])

theorem support_ofList_box {K D : ℕ} {l : List ℤ} (h : boxOK K D 0 l = true) :
    ∀ n ∈ (ofList l).support, n % K ≤ D := by
  intro n hn
  rw [mem_support_iff, coeff_ofList] at hn
  by_contra hc
  exact hn (getD_eq_zero_of_boxOK l 0 h n (by simpa using hc))

/-- Reversal maps the box `{K a + b : a, b ≤ D}` into itself. -/
theorem rev_mod_le {K D : ℕ} (hK : 2 * D < K) {n : ℕ} (hn : n < D + K * D + 1)
    (hb : n % K ≤ D) : (D + K * D - n) % K ≤ D ∧ (D + K * D - n) / K = D - n / K ∧
      (D + K * D - n) % K = D - n % K := by
  have hKpos : 0 < K := by omega
  have h1 := Nat.div_add_mod n K
  have ha : n / K ≤ D := by
    by_contra h
    have : K * (D + 1) ≤ K * (n / K) := Nat.mul_le_mul_left K (by omega)
    rw [Nat.mul_add, mul_one] at this; omega
  have hKa : K * (n / K) ≤ K * D := Nat.mul_le_mul_left K ha
  have heq : D + K * D - n = (D - n % K) + K * (D - n / K) := by
    rw [Nat.mul_sub]; omega
  have hlt : D - n % K < K := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]; omega
  · rw [heq, Nat.add_mul_div_left _ _ hKpos, Nat.div_eq_of_lt hlt, zero_add]
  · rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem support_ofList_reverse_box {K D : ℕ} (hK : 2 * D < K) {l : List ℤ}
    (hlen : l.length = D + K * D + 1) (h : boxOK K D 0 l = true) :
    ∀ n ∈ (ofList l.reverse).support, n % K ≤ D := by
  intro n hn
  rw [mem_support_iff, coeff_ofList] at hn
  have hnl : n < l.length := by
    by_contra hc
    exact hn (List.getD_eq_default _ _ (by simp; omega))
  rw [List.getD_eq_getElem _ _ (by simpa using hnl), List.getElem_reverse] at hn
  set m := l.length - 1 - n with hm
  have hml : m < l.length := by omega
  have hbox : m % K ≤ D := by
    by_contra hc
    have := getD_eq_zero_of_boxOK l 0 h m (by simpa using hc)
    rw [List.getD_eq_getElem _ _ hml] at this
    exact hn this
  have hn' : n = D + K * D - m := by omega
  rw [hn']
  exact (rev_mod_le hK (by omega) hbox).1


theorem evTorus_ofList (K : ℕ) (u v : ℂ) (l : List ℤ) :
    evTorus K u v (ofList l) = ∑ n ∈ Finset.range l.length, (l.getD n 0 : ℂ) * mono K u v n := by
  show (ofList l).sum (fun n a => (a : ℂ) * mono K u v n) = _
  rw [sum_over_range' _ (by simp) _ (natDegree_ofList_lt l), Finset.sum_range_succ]
  simp only [coeff_ofList, List.getD_eq_default _ _ le_rfl, Int.cast_zero, zero_mul, add_zero]

theorem norm_mono {K : ℕ} {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (n : ℕ) :
    ‖mono K u v n‖ = 1 := by
  simp [mono, hu, hv]

theorem conj_eq_inv {u : ℂ} (hu : ‖u‖ = 1) : conj u = u⁻¹ := by
  have h : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu]; norm_num
  rw [Complex.inv_def, h]; simp

theorem pow_sub_eq_mul_conj {u : ℂ} (hu : ‖u‖ = 1) {a D : ℕ} (ha : a ≤ D) :
    u ^ (D - a) = u ^ D * conj (u ^ a) := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  rw [map_pow, conj_eq_inv hu, inv_pow, ← pow_sub₀ _ hu0 ha]

theorem getD_reverse (l : List ℤ) {n : ℕ} (hn : n < l.length) :
    l.reverse.getD n 0 = l.getD (l.length - 1 - n) 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_reverse,
    List.getD_eq_getElem _ _ (by omega)]

/-- On the torus, the reversed coefficient list evaluates to `u^D v^D` times the conjugate. -/
theorem evTorus_ofList_reverse {K D : ℕ} (hK : 2 * D < K) {u v : ℂ} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) {l : List ℤ} (hlen : l.length = D + K * D + 1) (h : boxOK K D 0 l = true) :
    evTorus K u v (ofList l.reverse) =
      mono K u v (D + K * D) * conj (evTorus K u v (ofList l)) := by
  rw [evTorus_ofList, evTorus_ofList, List.length_reverse, map_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [getD_reverse l (by omega), show l.length - 1 - (l.length - 1 - m) = m by omega]
  by_cases hz : l.getD m 0 = 0
  · rw [hz]; simp
  have hbox : m % K ≤ D := by
    by_contra hc
    exact hz (getD_eq_zero_of_boxOK l 0 h m (by simpa using hc))
  obtain ⟨-, hdiv, hmod⟩ := rev_mod_le hK (by omega) hbox
  have hKD : (D + K * D) / K = D ∧ (D + K * D) % K = D := by
    have hKpos : 0 < K := by omega
    constructor
    · rw [Nat.add_mul_div_left _ _ hKpos, Nat.div_eq_of_lt (by omega), zero_add]
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have ha : m / K ≤ D := by
    have := Nat.div_le_div_right (c := K) (show m ≤ D + K * D by omega)
    rwa [hKD.1] at this
  rw [show l.length - 1 - m = D + K * D - m by omega]
  simp only [mono, hdiv, hmod, hKD.1, hKD.2, map_mul, map_intCast]
  rw [pow_sub_eq_mul_conj hu ha, pow_sub_eq_mul_conj hv hbox]
  ring

/-! ### An integer sum-of-squares certificate on the two-torus -/

/-- `u^D v^D |h|²` (real part) for `h = P + i Q`, as an integer polynomial in the flat index. -/
noncomputable def sqRe (re im : List ℤ) : ℤ[X] :=
  ofList re * ofList re.reverse + ofList im * ofList im.reverse

/-- `u^D v^D |h|²` (imaginary part) for `h = P + i Q`. -/
noncomputable def sqIm (re im : List ℤ) : ℤ[X] :=
  ofList im * ofList re.reverse - ofList re * ofList im.reverse

/-- Weighted sum of the `sqRe` of a list of weighted Gaussian-integer polynomials. -/
noncomputable def colsRe : List (ℕ × List ℤ × List ℤ) → ℤ[X]
  | [] => 0
  | t :: ts => C (t.1 : ℤ) * sqRe t.2.1 t.2.2 + colsRe ts

/-- Weighted sum of the `sqIm`. -/
noncomputable def colsIm : List (ℕ × List ℤ × List ℤ) → ℤ[X]
  | [] => 0
  | t :: ts => C (t.1 : ℤ) * sqIm t.2.1 t.2.2 + colsIm ts

/-- Kronecker value of `sqRe`. -/
def sqReZ (x : ℤ) (re im : List ℤ) : ℤ :=
  hornerAsc x re * hornerRev x 0 re + hornerAsc x im * hornerRev x 0 im

/-- Kronecker value of `sqIm`. -/
def sqImZ (x : ℤ) (re im : List ℤ) : ℤ :=
  hornerAsc x im * hornerRev x 0 re - hornerAsc x re * hornerRev x 0 im

/-- Kronecker value of `colsRe`. -/
def colsReZ (x : ℤ) : List (ℕ × List ℤ × List ℤ) → ℤ
  | [] => 0
  | t :: ts => (t.1 : ℤ) * sqReZ x t.2.1 t.2.2 + colsReZ x ts

/-- Kronecker value of `colsIm`. -/
def colsImZ (x : ℤ) : List (ℕ × List ℤ × List ℤ) → ℤ
  | [] => 0
  | t :: ts => (t.1 : ℤ) * sqImZ x t.2.1 t.2.2 + colsImZ x ts

/-- The `ℓ¹` budget `Σ w (‖P‖₁ + ‖Q‖₁)²`. -/
def colsBeta : List (ℕ × List ℤ × List ℤ) → ℕ
  | [] => 0
  | t :: ts => t.1 * (absSum t.2.1 + absSum t.2.2) ^ 2 + colsBeta ts

theorem colsReZ_append (x : ℤ) (a b : List (ℕ × List ℤ × List ℤ)) :
    colsReZ x (a ++ b) = colsReZ x a + colsReZ x b := by
  induction a with
  | nil => simp [colsReZ]
  | cons t ts ih => simp only [List.cons_append, colsReZ, ih]; ring

theorem colsImZ_append (x : ℤ) (a b : List (ℕ × List ℤ × List ℤ)) :
    colsImZ x (a ++ b) = colsImZ x a + colsImZ x b := by
  induction a with
  | nil => simp [colsImZ]
  | cons t ts ih => simp only [List.cons_append, colsImZ, ih]; ring

theorem colsBeta_append (a b : List (ℕ × List ℤ × List ℤ)) :
    colsBeta (a ++ b) = colsBeta a + colsBeta b := by
  induction a with
  | nil => simp [colsBeta]
  | cons t ts ih => simp only [List.cons_append, colsBeta, ih]; ring

theorem eval_sqRe (x : ℤ) (re im : List ℤ) : (sqRe re im).eval x = sqReZ x re im := by
  simp [sqRe, sqReZ, eval_ofList, hornerRev_eq]

theorem eval_sqIm (x : ℤ) (re im : List ℤ) : (sqIm re im).eval x = sqImZ x re im := by
  simp [sqIm, sqImZ, eval_ofList, hornerRev_eq]

theorem eval_colsRe (x : ℤ) (l : List (ℕ × List ℤ × List ℤ)) :
    (colsRe l).eval x = colsReZ x l := by
  induction l with
  | nil => simp [colsRe, colsReZ]
  | cons t ts ih => simp [colsRe, colsReZ, ih, eval_sqRe]

theorem eval_colsIm (x : ℤ) (l : List (ℕ × List ℤ × List ℤ)) :
    (colsIm l).eval x = colsImZ x l := by
  induction l with
  | nil => simp [colsIm, colsImZ]
  | cons t ts ih => simp [colsIm, colsImZ, ih, eval_sqIm]

theorem abs_coeff_sqRe_le (re im : List ℤ) (n : ℕ) :
    |(sqRe re im).coeff n| ≤ ((absSum re + absSum im) ^ 2 : ℕ) := by
  have h1 := abs_coeff_ofList_mul_le re re.reverse n
  have h2 := abs_coeff_ofList_mul_le im im.reverse n
  rw [absSum_reverse] at h1 h2
  rw [sqRe, coeff_add]
  push_cast
  have := abs_add_le ((ofList re * ofList re.reverse).coeff n)
    ((ofList im * ofList im.reverse).coeff n)
  nlinarith [Int.natCast_nonneg (absSum re), Int.natCast_nonneg (absSum im)]

theorem abs_coeff_sqIm_le (re im : List ℤ) (n : ℕ) :
    |(sqIm re im).coeff n| ≤ ((absSum re + absSum im) ^ 2 : ℕ) := by
  have h1 := abs_coeff_ofList_mul_le im re.reverse n
  have h2 := abs_coeff_ofList_mul_le re im.reverse n
  rw [absSum_reverse] at h1 h2
  rw [sqIm, coeff_sub]
  push_cast
  have := abs_sub ((ofList im * ofList re.reverse).coeff n)
    ((ofList re * ofList im.reverse).coeff n)
  nlinarith [Int.natCast_nonneg (absSum re), Int.natCast_nonneg (absSum im)]

theorem abs_coeff_colsRe_le (l : List (ℕ × List ℤ × List ℤ)) (n : ℕ) :
    |(colsRe l).coeff n| ≤ (colsBeta l : ℤ) := by
  induction l with
  | nil => simp [colsRe, colsBeta]
  | cons t ts ih =>
    rw [colsRe, coeff_add, coeff_C_mul]
    simp only [colsBeta, Nat.cast_add, Nat.cast_mul]
    have h := abs_coeff_sqRe_le t.2.1 t.2.2 n
    calc |(t.1 : ℤ) * (sqRe t.2.1 t.2.2).coeff n + (colsRe ts).coeff n|
        ≤ |(t.1 : ℤ) * (sqRe t.2.1 t.2.2).coeff n| + |(colsRe ts).coeff n| := abs_add_le _ _
      _ ≤ (t.1 : ℤ) * ((absSum t.2.1 + absSum t.2.2) ^ 2 : ℕ) + colsBeta ts := by
          rw [abs_mul, Nat.abs_cast]
          exact add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) ih

theorem abs_coeff_colsIm_le (l : List (ℕ × List ℤ × List ℤ)) (n : ℕ) :
    |(colsIm l).coeff n| ≤ (colsBeta l : ℤ) := by
  induction l with
  | nil => simp [colsIm, colsBeta]
  | cons t ts ih =>
    rw [colsIm, coeff_add, coeff_C_mul]
    simp only [colsBeta, Nat.cast_add, Nat.cast_mul]
    have h := abs_coeff_sqIm_le t.2.1 t.2.2 n
    calc |(t.1 : ℤ) * (sqIm t.2.1 t.2.2).coeff n + (colsIm ts).coeff n|
        ≤ |(t.1 : ℤ) * (sqIm t.2.1 t.2.2).coeff n| + |(colsIm ts).coeff n| := abs_add_le _ _
      _ ≤ (t.1 : ℤ) * ((absSum t.2.1 + absSum t.2.2) ^ 2 : ℕ) + colsBeta ts := by
          rw [abs_mul, Nat.abs_cast]
          exact add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) ih

/-- Boolean check: every entry `c` of the list satisfies `2 (β + |c|) < x`. -/
def allSmall (x : ℤ) (β : ℕ) : List ℤ → Bool
  | [] => true
  | c :: cs => decide (2 * ((β : ℤ) + c.natAbs) < x) && allSmall x β cs

theorem allSmall_spec {x : ℤ} {β : ℕ} :
    ∀ (l : List ℤ), allSmall x β l = true → ∀ c ∈ l, 2 * ((β : ℤ) + |c|) < x
  | [], _, c, hc => by simp at hc
  | d :: ds, h, c, hc => by
    simp only [allSmall, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [← Int.natCast_natAbs]; exact h.1
    · exact allSmall_spec ds h.2 c hc

/-- A weighted pair of flat coefficient lists of the right length satisfying the box condition. -/
def ColShape (D : ℕ) (t : ℕ × List ℤ × List ℤ) : Prop :=
  t.2.1.length = D + (2 * D + 1) * D + 1 ∧ t.2.2.length = D + (2 * D + 1) * D + 1 ∧
    boxOK (2 * D + 1) D 0 t.2.1 = true ∧ boxOK (2 * D + 1) D 0 t.2.2 = true

/-- The data of an integer sum-of-squares certificate for `B |q|² ≤ A` on the two-torus, with
`q = P_q + i Q_q` and `A - B |q|² - Σ_k w_k |P_k + i Q_k|²` verified by Kronecker substitution
at `x`. -/
structure SosCert where
  /-- the degree `D`; the flat index uses `K = 2 D + 1` -/
  D : ℕ
  /-- the Kronecker base -/
  x : ℤ
  /-- the constant `A` -/
  A : ℕ
  /-- the weight `B` of `|q|²` -/
  B : ℕ
  /-- real parts of the coefficients of `q` -/
  qre : List ℤ
  /-- imaginary parts of the coefficients of `q` -/
  qim : List ℤ
  /-- weighted polynomials `(w_k, P_k, Q_k)` -/
  cols : List (ℕ × List ℤ × List ℤ)

namespace SosCert

variable (c : SosCert)

/-- `K = 2D + 1`. -/
abbrev K : ℕ := 2 * c.D + 1

/-- The length `D + K D + 1` of the flat coefficient lists. -/
abbrev len : ℕ := c.D + c.K * c.D + 1

/-- `u^D v^D (A - B |q|² - Σ_k w_k |h_k|²)` (real part, flat index). -/
noncomputable def phiRe : ℤ[X] :=
  C (c.A : ℤ) * X ^ (c.D + c.K * c.D) - C (c.B : ℤ) * sqRe c.qre c.qim - colsRe c.cols

/-- Imaginary part. -/
noncomputable def phiIm : ℤ[X] := -(C (c.B : ℤ) * sqIm c.qre c.qim) - colsIm c.cols

/-- Kronecker value of `phiRe`. -/
def ereZ : ℤ := c.A * c.x ^ (c.D + c.K * c.D) - c.B * sqReZ c.x c.qre c.qim - colsReZ c.x c.cols

/-- Kronecker value of `phiIm`. -/
def eimZ : ℤ := -(c.B * sqImZ c.x c.qre c.qim) - colsImZ c.x c.cols

/-- The coefficient budget. -/
def beta : ℕ := c.A + c.B * (absSum c.qre + absSum c.qim) ^ 2 + colsBeta c.cols

/-- Shape of all coefficient lists. -/
def Shape : Prop := ColShape c.D (0, c.qre, c.qim) ∧ ∀ t ∈ c.cols, ColShape c.D t

/-- Given the Kronecker values `Ere = ereZ`, `Eim = eimZ`, a coefficient budget `β ≥ beta` and
balanced base-`x` expansions `rre`, `rim` (the coefficients of the remainder), check the
expansions, the coefficient bounds and the dominance of the constant term. -/
def tailOK (Ere Eim : ℤ) (β : ℕ) (rre rim : List ℤ) : Bool :=
  decide (0 < c.x) && decide (2 * (β : ℤ) < c.x) &&
    (rre.length == 2 * (c.D + c.K * c.D) + 1) && (rim.length == 2 * (c.D + c.K * c.D) + 1) &&
    (hornerAsc c.x rre == Ere) && (hornerAsc c.x rim == Eim) &&
    allSmall c.x β rre && allSmall c.x β rim &&
    decide (((absSum rre + absSum rim : ℕ) : ℤ) ≤ 2 * rre.getD (c.D + c.K * c.D) 0)

theorem eval_phiRe : (c.phiRe).eval c.x = c.ereZ := by
  simp [phiRe, ereZ, eval_sqRe, eval_colsRe]

theorem eval_phiIm : (c.phiIm).eval c.x = c.eimZ := by
  simp [phiIm, eimZ, eval_sqIm, eval_colsIm]

theorem abs_coeff_phiRe_le (n : ℕ) : |(c.phiRe).coeff n| ≤ (c.beta : ℤ) := by
  rw [phiRe, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow]
  have h1 := abs_coeff_sqRe_le c.qre c.qim n
  have h2 := abs_coeff_colsRe_le c.cols n
  have h3 : |(c.A : ℤ) * (if n = c.D + c.K * c.D then 1 else 0)| ≤ c.A := by
    split_ifs <;> simp
  have h4 : |(c.B : ℤ) * (sqRe c.qre c.qim).coeff n| ≤
      (c.B : ℤ) * ((absSum c.qre + absSum c.qim) ^ 2 : ℕ) := by
    rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  simp only [beta, Nat.cast_add, Nat.cast_mul] at h4 ⊢
  have e1 := abs_sub ((c.A : ℤ) * (if n = c.D + c.K * c.D then 1 else 0) -
    (c.B : ℤ) * (sqRe c.qre c.qim).coeff n) ((colsRe c.cols).coeff n)
  have e2 := abs_sub ((c.A : ℤ) * (if n = c.D + c.K * c.D then 1 else 0))
    ((c.B : ℤ) * (sqRe c.qre c.qim).coeff n)
  push_cast at h4 h1 h2 ⊢
  linarith


theorem abs_coeff_phiIm_le (n : ℕ) : |(c.phiIm).coeff n| ≤ (c.beta : ℤ) := by
  rw [phiIm, coeff_sub, coeff_neg, coeff_C_mul]
  have h1 := abs_coeff_sqIm_le c.qre c.qim n
  have h2 := abs_coeff_colsIm_le c.cols n
  have h4 : |(c.B : ℤ) * (sqIm c.qre c.qim).coeff n| ≤
      (c.B : ℤ) * ((absSum c.qre + absSum c.qim) ^ 2 : ℕ) := by
    rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  simp only [beta, Nat.cast_add, Nat.cast_mul] at h4 ⊢
  have e1 := abs_sub (-((c.B : ℤ) * (sqIm c.qre c.qim).coeff n)) ((colsIm c.cols).coeff n)
  rw [abs_neg] at e1
  push_cast at h4 h1 h2 ⊢
  have := Int.natCast_nonneg c.A
  linarith

end SosCert

theorem sum_range_abs_getD (l : List ℤ) :
    ∑ n ∈ Finset.range l.length, |l.getD n 0| = (absSum l : ℤ) := by
  induction l with
  | nil => simp [absSum]
  | cons c cs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, absSum, Nat.cast_add,
      Int.natCast_natAbs]
    ring

/-- The torus value `P + i Q` of a pair of flat integer coefficient lists. -/
noncomputable def hval (K : ℕ) (u v : ℂ) (re im : List ℤ) : ℂ :=
  evTorus K u v (ofList re) + evTorus K u v (ofList im) * I

/-- `Σ_k w_k |h_k|²` on the torus. -/
noncomputable def colsNorm (K : ℕ) (u v : ℂ) : List (ℕ × List ℤ × List ℤ) → ℝ
  | [] => 0
  | t :: ts => (t.1 : ℝ) * ‖hval K u v t.2.1 t.2.2‖ ^ 2 + colsNorm K u v ts

theorem colsNorm_nonneg (K : ℕ) (u v : ℂ) (l : List (ℕ × List ℤ × List ℤ)) :
    0 ≤ colsNorm K u v l := by
  induction l with
  | nil => simp [colsNorm]
  | cons t ts ih => simp only [colsNorm]; positivity

section Torus

variable {D : ℕ} {u v : ℂ}

theorem evTorus_sq {re im : List ℤ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hre : re.length = D + (2 * D + 1) * D + 1) (him : im.length = D + (2 * D + 1) * D + 1)
    (bre : boxOK (2 * D + 1) D 0 re = true) (bim : boxOK (2 * D + 1) D 0 im = true) :
    evTorus (2 * D + 1) u v (sqRe re im) + evTorus (2 * D + 1) u v (sqIm re im) * I =
      mono (2 * D + 1) u v (D + (2 * D + 1) * D) *
        ((‖hval (2 * D + 1) u v re im‖ ^ 2 : ℝ) : ℂ) := by
  have hK : 2 * D < 2 * D + 1 := by omega
  have sre := support_ofList_box bre
  have sim := support_ofList_box bim
  have srr := support_ofList_reverse_box hK hre bre
  have sir := support_ofList_reverse_box hK him bim
  rw [sqRe, sqIm, map_add, map_sub, evTorus_mul hK u v _ _ sre srr,
    evTorus_mul hK u v _ _ sim sir, evTorus_mul hK u v _ _ sim srr,
    evTorus_mul hK u v _ _ sre sir, evTorus_ofList_reverse hK hu hv hre bre,
    evTorus_ofList_reverse hK hu hv him bim]
  push_cast
  rw [← Complex.mul_conj', hval, map_add, map_mul, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem evTorus_cols (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∀ (l : List (ℕ × List ℤ × List ℤ)), (∀ t ∈ l, ColShape D t) →
      evTorus (2 * D + 1) u v (colsRe l) + evTorus (2 * D + 1) u v (colsIm l) * I =
        mono (2 * D + 1) u v (D + (2 * D + 1) * D) * ((colsNorm (2 * D + 1) u v l : ℝ) : ℂ)
  | [], _ => by simp [colsRe, colsIm, colsNorm]
  | t :: ts, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h t List.mem_cons_self
    have ih := evTorus_cols hu hv ts fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
    have hsq := evTorus_sq hu hv h1 h2 h3 h4
    rw [colsRe, colsIm, map_add, map_add, evTorus_C_mul, evTorus_C_mul, colsNorm]
    push_cast at hsq ih ⊢
    linear_combination (t.1 : ℂ) * hsq + ih

end Torus

/-- Real part of `Σₙ (aₙ + i bₙ) mₙ` with `|mₙ| = 1`, `m_c = 1`. -/
theorem re_sum_ge (R c : ℕ) (a b : ℕ → ℤ) (m : ℕ → ℂ) (hm : ∀ n, ‖m n‖ = 1) (hmc : m c = 1)
    (hc : c < R) :
    2 * (a c : ℝ) - ∑ n ∈ Finset.range R, ((|(a n : ℝ)|) + |(b n : ℝ)|) ≤
      (∑ n ∈ Finset.range R, ((a n : ℂ) + b n * I) * m n).re := by
  rw [Complex.re_sum]
  have key : ∀ n ∈ Finset.range R,
      -((|(a n : ℝ)|) + |(b n : ℝ)|) + (if n = c then 2 * (a c : ℝ) else 0) ≤
        (((a n : ℂ) + b n * I) * m n).re := by
    intro n _
    have hre : -‖((a n : ℂ) + b n * I) * m n‖ ≤ (((a n : ℂ) + b n * I) * m n).re := by
      have h1 := Complex.abs_re_le_norm (((a n : ℂ) + b n * I) * m n)
      have h2 := neg_abs_le ((((a n : ℂ) + b n * I) * m n).re)
      linarith
    have hn : ‖((a n : ℂ) + b n * I) * m n‖ ≤ |(a n : ℝ)| + |(b n : ℝ)| := by
      rw [norm_mul, hm, mul_one]
      calc ‖(a n : ℂ) + b n * I‖ ≤ ‖(a n : ℂ)‖ + ‖(b n : ℂ) * I‖ := norm_add_le _ _
        _ = |(a n : ℝ)| + |(b n : ℝ)| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast]
    split_ifs with h
    · subst h
      rw [hmc, mul_one]
      simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero]
      have := le_abs_self (a n : ℝ); have := abs_nonneg (b n : ℝ); linarith
    · linarith
  have := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range R) c,
    if_pos (Finset.mem_range.mpr hc), Finset.sum_neg_distrib] at this
  linarith

namespace SosCert

variable (c : SosCert)

/-- **Soundness of the sum-of-squares certificate**: `B |q|² ≤ A` on the two-torus. -/
theorem sos_bound (hshape : c.Shape) (Ere Eim : ℤ) (β : ℕ) (rre rim : List ℤ)
    (hre : c.ereZ = Ere) (him : c.eimZ = Eim) (hbeta : c.beta ≤ β)
    (htail : c.tailOK Ere Eim β rre rim = true) {u v : ℂ} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) : (c.B : ℝ) * ‖hval c.K u v c.qre c.qim‖ ^ 2 ≤ c.A := by
  simp only [tailOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htail
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx, hβ⟩, hlr⟩, hli⟩, hre'⟩, him'⟩, hsr⟩, hsi⟩, hmar⟩ := htail
  have hbeta' : (c.beta : ℤ) ≤ β := by exact_mod_cast hbeta
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hshape
  set R := 2 * (c.D + c.K * c.D) + 1 with hR
  have Pre : c.phiRe = ofList rre :=
    eq_ofList_of_eval_eq hx _ rre _ (fun n => (c.abs_coeff_phiRe_le n).trans hbeta')
      (allSmall_spec rre hsr) hβ
      (by rw [eval_phiRe, hre, hre'])
  have Pim : c.phiIm = ofList rim :=
    eq_ofList_of_eval_eq hx _ rim _ (fun n => (c.abs_coeff_phiIm_le n).trans hbeta')
      (allSmall_spec rim hsi) hβ
      (by rw [eval_phiIm, him, him'])
  set m0 := mono c.K u v (c.D + c.K * c.D) with hm0
  have hm0n : ‖m0‖ = 1 := norm_mono hu hv _
  have hL : evTorus c.K u v c.phiRe + evTorus c.K u v c.phiIm * I =
      m0 * (((c.A : ℝ) - c.B * ‖hval c.K u v c.qre c.qim‖ ^ 2 -
        colsNorm c.K u v c.cols : ℝ) : ℂ) := by
    have hq := evTorus_sq (D := c.D) hu hv h1 h2 h3 h4
    have hc := evTorus_cols (D := c.D) hu hv c.cols h5
    rw [phiRe, phiIm, map_sub, map_sub, map_sub, map_neg, evTorus_C_mul, evTorus_C_mul,
      evTorus_C_mul, evTorus_X_pow]
    push_cast at hq hc ⊢
    linear_combination (-(c.B : ℂ)) * hq - hc
  have hRhs : evTorus c.K u v (ofList rre) + evTorus c.K u v (ofList rim) * I =
      ∑ n ∈ Finset.range R, ((rre.getD n 0 : ℂ) + rim.getD n 0 * I) * mono c.K u v n := by
    rw [evTorus_ofList, evTorus_ofList, hlr, hli, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [Pre, Pim, hRhs] at hL
  have hconj : conj m0 * m0 = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hm0n]; simp
  set z : ℝ := (c.A : ℝ) - c.B * ‖hval c.K u v c.qre c.qim‖ ^ 2 - colsNorm c.K u v c.cols
    with hzdef
  have hz : (z : ℂ) = ∑ n ∈ Finset.range R,
      ((rre.getD n 0 : ℂ) + rim.getD n 0 * I) * (conj m0 * mono c.K u v n) := by
    have h := congrArg (fun w => conj m0 * w) hL
    beta_reduce at h
    rw [← mul_assoc, hconj, one_mul] at h
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have hge := re_sum_ge R (c.D + c.K * c.D) (fun n => rre.getD n 0) (fun n => rim.getD n 0)
    (fun n => conj m0 * mono c.K u v n)
    (fun n => by rw [norm_mul, Complex.norm_conj, hm0n, norm_mono hu hv, one_mul])
    (by show conj m0 * mono c.K u v (c.D + c.K * c.D) = 1; rw [← hm0, hconj]) (by omega)
  beta_reduce at hge
  rw [← hz, Complex.ofReal_re] at hge
  have hsum : ∑ n ∈ Finset.range R, ((|((rre.getD n 0 : ℤ) : ℝ)|) + |((rim.getD n 0 : ℤ) : ℝ)|) =
      ((absSum rre + absSum rim : ℕ) : ℝ) := by
    have e1 := sum_range_abs_getD rre
    have e2 := sum_range_abs_getD rim
    rw [hlr] at e1; rw [hli] at e2
    rw [Finset.sum_add_distrib]
    have e1' := congrArg (fun t : ℤ => (t : ℝ)) e1
    have e2' := congrArg (fun t : ℤ => (t : ℝ)) e2
    simp only [Int.cast_sum, Int.cast_abs, Int.cast_natCast] at e1' e2'
    rw [e1', e2']; push_cast; ring
  rw [hsum] at hge
  have hmar' : ((absSum rre + absSum rim : ℕ) : ℝ) ≤ 2 * (rre.getD (c.D + c.K * c.D) 0 : ℝ) := by
    exact_mod_cast hmar
  have := colsNorm_nonneg c.K u v c.cols
  have hzpos : 0 ≤ z := by linarith
  rw [hzdef] at hzpos
  linarith

end SosCert

/-! ### Graded operators on `⊕_{k ≤ D} ℂ^w` -/

section Graded

open Matrix PolydiskSchurAglerAndHolbrook

variable {D w : ℕ}

/-- The index set `{0, …, D} × {0, …, w - 1}` of a graded space. -/
abbrev GIdx (D w : ℕ) := Fin (D + 1) × Fin w

/-- The graded operator mapping level `k` to level `k + 1` by the block `blk k`. -/
noncomputable def gradedOp (D w : ℕ) (blk : ℕ → Matrix (Fin w) (Fin w) ℂ) :
    Matrix (GIdx D w) (GIdx D w) ℂ :=
  fun p q => if (p.1 : ℕ) = q.1 + 1 then blk q.1 p.2 q.2 else 0

/-- A vector concentrated on level `k`. -/
noncomputable def embed (D w : ℕ) (k : ℕ) (y : Fin w → ℂ) : GIdx D w → ℂ :=
  fun p => if (p.1 : ℕ) = k then y p.2 else 0

theorem gradedOp_mulVec_embed (blk : ℕ → Matrix (Fin w) (Fin w) ℂ) {k : ℕ} (hk : k + 1 ≤ D)
    (y : Fin w → ℂ) : gradedOp D w blk *ᵥ embed D w k y = embed D w (k + 1) (blk k *ᵥ y) := by
  funext p
  simp only [mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (D + 1))]
  · by_cases h : (p.1 : ℕ) = k + 1
    · simp [gradedOp, embed, h, mulVec, dotProduct]
    · simp [gradedOp, embed, h]
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ => ?_
    have : (b : ℕ) ≠ k := fun h => hb (Fin.ext h)
    simp [embed, this]
  · simp

theorem gradedOp_mul_apply (A B : ℕ → Matrix (Fin w) (Fin w) ℂ) (p q : GIdx D w) :
    (gradedOp D w A * gradedOp D w B) p q =
      if (p.1 : ℕ) = q.1 + 2 then (A (q.1 + 1) * B q.1) p.2 q.2 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  split_ifs with h
  · have hlt : (q.1 : ℕ) + 1 < D + 1 := by have := p.1.isLt; omega
    rw [Finset.sum_eq_single (⟨(q.1 : ℕ) + 1, hlt⟩ : Fin (D + 1))]
    · simp only [gradedOp, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : (p.1 : ℕ) = (q.1 : ℕ) + 1 + 1 := by omega
      simp [h1]
    · intro b _ hb
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [gradedOp]
      split_ifs with h1 h2
      · exact absurd (Fin.ext (by simp only; omega)) hb
      · simp
      · simp
      · simp
    · simp
  · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j _ => ?_
    simp only [gradedOp]
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · simp

theorem gradedOp_commute (A B : ℕ → Matrix (Fin w) (Fin w) ℂ)
    (h : ∀ k, k + 2 ≤ D → A (k + 1) * B k = B (k + 1) * A k) :
    Commute (gradedOp D w A) (gradedOp D w B) := by
  show _ * _ = _ * _
  ext p q
  rw [gradedOp_mul_apply, gradedOp_mul_apply]
  split_ifs with hpq
  · rw [h q.1 (by have := p.1.isLt; omega)]
  · rfl

theorem gradedOp_mulVec_zero (blk : ℕ → Matrix (Fin w) (Fin w) ℂ) (x : GIdx D w → ℂ)
    (i : Fin w) : (gradedOp D w blk *ᵥ x) (0, i) = 0 := by
  simp only [mulVec, dotProduct, gradedOp]
  refine Finset.sum_eq_zero fun q _ => ?_
  simp

theorem gradedOp_mulVec_succ (blk : ℕ → Matrix (Fin w) (Fin w) ℂ) (x : GIdx D w → ℂ)
    (k : Fin D) (i : Fin w) :
    (gradedOp D w blk *ᵥ x) (k.succ, i) = (blk k *ᵥ fun j => x (k.castSucc, j)) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k.castSucc]
  · simp [gradedOp]
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [gradedOp, Fin.val_succ]
    split_ifs with h1
    · exact absurd (Fin.ext (by simp only [Fin.val_castSucc]; omega)) hb
    · simp
  · simp

theorem isContraction_gradedOp (blk : ℕ → Matrix (Fin w) (Fin w) ℂ)
    (h : ∀ k, k < D → IsContraction (blk k)) : IsContraction (gradedOp D w blk) := by
  rw [isContraction_iff]
  intro x
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (f := fun a => ∑ b, ‖x (a, b)‖ ^ 2)]
  simp only [gradedOp_mulVec_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, zero_add, gradedOp_mulVec_succ]
  have hk : ∀ k : Fin D, ∑ i, ‖(blk k *ᵥ fun j => x (k.castSucc, j)) i‖ ^ 2 ≤
      ∑ i, ‖x (k.castSucc, i)‖ ^ 2 := fun k =>
    (isContraction_iff _).mp (h k k.isLt) _
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
  have h2 : 0 ≤ ∑ i, ‖x (Fin.last D, i)‖ ^ 2 := by positivity
  linarith

/-- Iterated application of the blocks: `climb blk k n y = blk (k+n-1) ⋯ blk k y`. -/
noncomputable def climb (blk : ℕ → Matrix (Fin w) (Fin w) ℂ) (k : ℕ) :
    ℕ → (Fin w → ℂ) → Fin w → ℂ
  | 0, y => y
  | n + 1, y => blk (k + n) *ᵥ climb blk k n y

theorem pow_mulVec_embed (blk : ℕ → Matrix (Fin w) (Fin w) ℂ) (k : ℕ) (y : Fin w → ℂ) :
    ∀ n, k + n ≤ D → gradedOp D w blk ^ n *ᵥ embed D w k y = embed D w (k + n) (climb blk k n y)
  | 0, _ => by simp [climb]
  | n + 1, hn => by
    rw [pow_succ', ← mulVec_mulVec, pow_mulVec_embed blk k y n (by omega),
      gradedOp_mulVec_embed blk (by omega), climb]
    rfl

theorem climb_smul (blk : ℕ → Matrix (Fin w) (Fin w) ℂ) (k : ℕ) (c : ℂ) (y : Fin w → ℂ) :
    ∀ n, climb blk k n (c • y) = c • climb blk k n y
  | 0 => rfl
  | n + 1 => by rw [climb, climb, climb_smul blk k c y n, mulVec_smul]

theorem embed_sum {ι : Type*} (s : Finset ι) (k : ℕ) (y : ι → Fin w → ℂ) :
    embed D w k (∑ i ∈ s, y i) = ∑ i ∈ s, embed D w k (y i) := by
  funext p
  simp only [embed, Finset.sum_apply]
  split_ifs <;> simp

theorem embed_smul (k : ℕ) (c : ℂ) (y : Fin w → ℂ) :
    embed D w k (c • y) = c • embed D w k y := by
  funext p
  simp only [embed, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

end Graded

/-! ### Gaussian-integer blocks -/

section Blocks

open Matrix PolydiskSchurAglerAndHolbrook

variable {w : ℕ}

/-- The complex block `B̃ / s` of a Gaussian-integer block `B̃` with denominator `s`. -/
noncomputable def blockC (B : Matrix (Fin w) (Fin w) GaussianInt) (s : ℕ) :
    Matrix (Fin w) (Fin w) ℂ :=
  fun i j => (B i j : ℂ) / s

/-- Integer Hermitian factorisation `c (s² - B̃ᴴ B̃) = Σ_r d_r v_r v_rᴴ` with `d_r ≥ 0`. -/
def FactorOK (B : Matrix (Fin w) (Fin w) GaussianInt) (s c : ℕ) (d : Fin w → ℕ)
    (v : Fin w → Fin w → GaussianInt) : Prop :=
  0 < s ∧ 0 < c ∧ ∀ i j, (c : GaussianInt) * ((s : GaussianInt) * s * (if i = j then 1 else 0) -
    ∑ l, star (B l i) * B l j) = ∑ r, (d r : GaussianInt) * (v r i * star (v r j))

instance (B : Matrix (Fin w) (Fin w) GaussianInt) (s c : ℕ) (d : Fin w → ℕ)
    (v : Fin w → Fin w → GaussianInt) : Decidable (FactorOK B s c d v) := by
  unfold FactorOK; infer_instance

theorem isContraction_blockC {B : Matrix (Fin w) (Fin w) GaussianInt} {s c : ℕ}
    {d : Fin w → ℕ} {v : Fin w → Fin w → GaussianInt} (hOK : FactorOK B s c d v) :
    IsContraction (blockC B s) := by
  obtain ⟨hs, hc, h⟩ := hOK
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  set V : Fin w → Fin w → ℂ := fun r i => (v r i : ℂ)
  have key : 1 - (blockC B s)ᴴ * blockC B s =
      ((1 : ℂ) / ((s : ℂ) * s * c)) • ∑ r, (d r : ℂ) • vecMulVec (V r) (star (V r)) := by
    ext i j
    have hij := congrArg (fun z : GaussianInt => (z : ℂ)) (h i j)
    simp only [map_mul, map_sub, map_sum, map_natCast, GaussianInt.toComplex_star, apply_ite,
      map_one, map_zero, mul_ite, mul_one, mul_zero] at hij
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, conjTranspose_apply, blockC,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, vecMulVec_apply, Pi.star_apply, V,
      RCLike.star_def, map_div₀, Complex.conj_natCast, mul_ite, mul_one, mul_zero]
    rw [← hij]
    have hsum : ∑ l, (starRingEnd ℂ) (B l i : ℂ) / s * ((B l j : ℂ) / s) =
        (∑ l, (starRingEnd ℂ) (B l i : ℂ) * (B l j : ℂ)) / ((s : ℂ) * s) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      field_simp
    rw [hsum]
    split_ifs <;> field_simp <;> ring
  unfold IsContraction
  rw [key]
  refine PosSemidef.smul ?_ ?_
  · refine posSemidef_sum _ fun r _ => PosSemidef.smul (posSemidef_vecMulVec_self_star _) ?_
    exact_mod_cast Nat.zero_le _
  · rw [one_div]
    apply inv_nonneg.mpr
    exact_mod_cast Nat.zero_le _

/-- Integer counterpart of `climb`. -/
def climbZ (B : ℕ → Matrix (Fin w) (Fin w) GaussianInt) (k : ℕ) :
    ℕ → (Fin w → GaussianInt) → Fin w → GaussianInt
  | 0, y => y
  | n + 1, y => B (k + n) *ᵥ climbZ B k n y

theorem climb_blockC (B : ℕ → Matrix (Fin w) (Fin w) GaussianInt) (s : ℕ → ℕ) (k : ℕ)
    (y : Fin w → GaussianInt) : ∀ n,
    climb (fun j => blockC (B j) (s j)) k n (fun i => (y i : ℂ)) =
      fun i => (climbZ B k n y i : ℂ) / ∏ j ∈ Finset.range n, (s (k + j) : ℂ)
  | 0 => by simp [climb, climbZ]
  | n + 1 => by
    rw [climb, climb_blockC B s k y n]
    funext i
    simp only [mulVec, dotProduct, blockC, climbZ, Finset.prod_range_succ, map_sum, map_mul]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_mul_div_comm, mul_comm (s (k + n) : ℂ)]

end Blocks

/-! ### The homogeneous polynomial and its supremum on the closed tridisc -/

section TriPoly

open Matrix PolydiskSchurAglerAndHolbrook

variable (K D R : ℕ) (cf : ℕ → ℂ)

/-- `p = Σₙ cₙ z₀^{n / K} z₁^{n % K} z₂^{D - n / K - n % K}`. -/
noncomputable def triPoly : MvPolynomial (Fin 3) ℂ :=
  ∑ n ∈ Finset.range R, MvPolynomial.C (cf n) *
    (MvPolynomial.X 0 ^ (n / K) * MvPolynomial.X 1 ^ (n % K) * MvPolynomial.X 2 ^ (D - n / K - n % K))

/-- The polynomial function of `triPoly`. -/
noncomputable def triFun (z₀ z₁ z₂ : ℂ) : ℂ :=
  ∑ n ∈ Finset.range R, cf n * (z₀ ^ (n / K) * z₁ ^ (n % K) * z₂ ^ (D - n / K - n % K))

theorem eval_triPoly (z : Fin 3 → ℂ) :
    MvPolynomial.eval z (triPoly K D R cf) = triFun K D R cf (z 0) (z 1) (z 2) := by
  simp [triPoly, triFun]

variable {K D R cf}

theorem triFun_dehom (hhom : ∀ n < R, cf n ≠ 0 → n / K + n % K ≤ D) (z₀ z₁ z₂ : ℂ)
    (h₂ : z₂ ≠ 0) :
    triFun K D R cf z₀ z₁ z₂ = z₂ ^ D * ∑ n ∈ Finset.range R, cf n * mono K (z₀ / z₂) (z₁ / z₂) n := by
  rw [triFun, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  by_cases hc : cf n = 0
  · simp [hc]
  have hle := hhom n (Finset.mem_range.mp hn) hc
  have hD : D = (D - n / K - n % K) + n / K + n % K := by omega
  simp only [mono, div_pow]
  conv_rhs => rw [hD, pow_add, pow_add]
  field_simp

theorem norm_triFun_le {M : ℝ} (hhom : ∀ n < R, cf n ≠ 0 → n / K + n % K ≤ D)
    (htor : ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → ‖∑ n ∈ Finset.range R, cf n * mono K u v n‖ ≤ M)
    (z₀ z₁ z₂ : ℂ) (h₀ : ‖z₀‖ ≤ 1) (h₁ : ‖z₁‖ ≤ 1) (h₂ : ‖z₂‖ ≤ 1) :
    ‖triFun K D R cf z₀ z₁ z₂‖ ≤ M := by
  have torus : ∀ a b c : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → ‖triFun K D R cf a b c‖ ≤ M := by
    intro a b c ha hb hc
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    rw [triFun_dehom hhom a b c hc0, norm_mul, norm_pow, hc, one_pow, one_mul]
    exact htor _ _ (by rw [norm_div, ha, hc, div_one]) (by rw [norm_div, hb, hc, div_one])
  have hd : ∀ b c : ℂ, Differentiable ℂ (fun ζ => triFun K D R cf ζ b c) ∧
      Differentiable ℂ (fun ζ => triFun K D R cf b ζ c) ∧
      Differentiable ℂ (fun ζ => triFun K D R cf b c ζ) := by
    intro b c
    refine ⟨?_, ?_, ?_⟩ <;>
    · unfold triFun
      exact Differentiable.fun_sum fun n _ => by fun_prop
  have s₁ : ∀ a b c : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ ≤ 1 → ‖triFun K D R cf a b c‖ ≤ M :=
    fun a b c ha hb hc => norm_le_of_norm_le_on_circle (hd a b).2.2
      (fun ζ hζ => torus a b ζ ha hb hζ) hc
  have s₂ : ∀ a b c : ℂ, ‖a‖ = 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ‖triFun K D R cf a b c‖ ≤ M :=
    fun a b c ha hb hc => norm_le_of_norm_le_on_circle (hd a c).2.1
      (fun ζ hζ => s₁ a ζ c ha hζ hc) hb
  exact norm_le_of_norm_le_on_circle (hd z₁ z₂).1 (fun ζ hζ => s₂ ζ z₁ z₂ hζ h₁ h₂) h₀

theorem polyEval_triPoly_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Fin 3 → Matrix ι ι ℂ} (hT : PairwiseCommute T) (x : ι → ℂ) :
    polyEval T (triPoly K D R cf) *ᵥ x = ∑ n ∈ Finset.range R, cf n •
      (T 0 ^ (n / K) *ᵥ (T 1 ^ (n % K) *ᵥ (T 2 ^ (D - n / K - n % K) *ᵥ x))) := by
  rw [polyEval_eq hT, triPoly, map_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, map_mul, map_mul, map_pow, map_pow,
    map_pow, polyEvalHom_X, polyEvalHom_X, polyEvalHom_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

end TriPoly

/-- Boolean check of homogeneity: every nonzero entry at flat position `i + n` has
`(i + n) / K + (i + n) % K ≤ D`. -/
def homOK (K D : ℕ) : ℕ → List ℤ → Bool
  | _, [] => true
  | i, c :: cs => (c == 0 || decide (i / K + i % K ≤ D)) && homOK K D (i + 1) cs

theorem getD_eq_zero_of_homOK {K D : ℕ} :
    ∀ (l : List ℤ) (i : ℕ), homOK K D i l = true → ∀ n, D < (i + n) / K + (i + n) % K →
      l.getD n 0 = 0
  | [], _, _, n, _ => by simp
  | c :: cs, i, h, n, hn => by
    simp only [homOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    cases n with
    | zero =>
      simp only [List.getD_cons_zero]
      rcases h.1 with h1 | h1
      · exact h1
      · simp at hn; omega
    | succ n =>
      simp only [List.getD_cons_succ]
      exact getD_eq_zero_of_homOK cs (i + 1) h.2 n (by rwa [Nat.add_right_comm, Nat.add_assoc])

/-! ### Packed data -/

/-- Decoding of `n` signed integers packed in base `base` with offset `off`
(least significant digit first). -/
def unpack (base off : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n + 1, m => Int.subNatNat (m % base) off :: unpack base off n (m / base)

/-- Insert `gap` zeros after each of the first `r` blocks of `width` entries. -/
def padRows (width gap : ℕ) : ℕ → List ℤ → List ℤ
  | 0, l => l
  | r + 1, l => l.take width ++ (List.replicate gap 0 ++ padRows width gap r (l.drop width))

/-- Flat coefficient list of length `D + (2D+1) D + 1` from a packed list of entries of the box
`{(a, b) : a, b ≤ D}` in lexicographic order, preceded by `k` zeros. -/
def flatCol (D base off k m : ℕ) : List ℤ :=
  padRows (D + 1) D D (List.replicate k 0 ++ unpack base off ((D + 1) * (D + 1) - k) m)

/-- A weighted Gaussian-integer polynomial from packed data `(k, w, re, im)`. -/
def decodeCol (D base off : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : ℕ × List ℤ × List ℤ :=
  (t.2.1, flatCol D base off t.1 t.2.2.1, flatCol D base off t.1 t.2.2.2)

theorem length_unpack (base off : ℕ) : ∀ n m, (unpack base off n m).length = n
  | 0, _ => rfl
  | n + 1, m => by simp [unpack, length_unpack base off n]

theorem boxOK_append (K D : ℕ) : ∀ (i : ℕ) (a b : List ℤ),
    boxOK K D i (a ++ b) = (boxOK K D i a && boxOK K D (i + a.length) b)
  | _, [], b => by simp [boxOK]
  | i, c :: cs, b => by
    simp only [List.cons_append, boxOK, boxOK_append K D (i + 1) cs b, List.length_cons,
      Bool.and_assoc]
    congr 3; omega

theorem boxOK_replicate_zero (K D : ℕ) : ∀ (i n : ℕ), boxOK K D i (List.replicate n 0) = true
  | _, 0 => rfl
  | i, n + 1 => by simp [List.replicate_succ, boxOK, boxOK_replicate_zero K D (i + 1) n]

theorem boxOK_row {K D : ℕ} (hK : D < K) : ∀ (j i : ℕ) (l : List ℤ), i % K = 0 →
    j + l.length ≤ D + 1 → boxOK K D (i + j) l = true
  | _, _, [], _, _ => rfl
  | j, i, c :: cs, hi, hl => by
    simp only [boxOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨Or.inr ?_, ?_⟩
    · simp only [List.length_cons] at hl
      rw [Nat.add_mod, hi, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]; omega
    · have := boxOK_row hK (j + 1) i cs hi (by simp at hl; omega)
      rwa [← Nat.add_assoc] at this

theorem boxOK_padRows (D : ℕ) : ∀ (r i : ℕ) (l : List ℤ), i % (2 * D + 1) = 0 →
    l.length = (r + 1) * (D + 1) → boxOK (2 * D + 1) D i (padRows (D + 1) D r l) = true
  | 0, i, l, hi, hl => by
    have := boxOK_row (K := 2 * D + 1) (D := D) (by omega) 0 i l hi (by simp at hl; omega)
    simpa [padRows] using this
  | r + 1, i, l, hi, hl => by
    have htake : (l.take (D + 1)).length = D + 1 := by
      rw [List.length_take]; rw [hl]; apply min_eq_left; nlinarith
    rw [padRows, boxOK_append, boxOK_append, htake, List.length_replicate]
    have h1 : boxOK (2 * D + 1) D i (l.take (D + 1)) = true := by
      simpa using boxOK_row (K := 2 * D + 1) (D := D) (by omega) 0 i (l.take (D + 1)) hi
        (by rw [htake]; omega)
    rw [h1, boxOK_replicate_zero, Bool.true_and, Bool.true_and]
    apply boxOK_padRows D r
    · rw [show i + (D + 1) + D = i + 1 * (2 * D + 1) by ring, Nat.add_mul_mod_self_right, hi]
    · rw [List.length_drop, hl]; rw [Nat.add_mul, one_mul]; omega

theorem length_padRows (width gap : ℕ) : ∀ (r : ℕ) (l : List ℤ), r * width ≤ l.length →
    (padRows width gap r l).length = l.length + r * gap
  | 0, l, _ => by simp [padRows]
  | r + 1, l, h => by
    rw [padRows, List.length_append, List.length_append, List.length_replicate,
      length_padRows width gap r _ (by rw [List.length_drop]; rw [Nat.add_mul] at h; omega),
      List.length_take, List.length_drop]
    rw [Nat.add_mul] at h
    rw [min_eq_left (by omega)]
    rw [Nat.add_mul, one_mul]; omega

theorem shape_flatCol (D base off k m : ℕ) (hk : k ≤ (D + 1) * (D + 1)) :
    (flatCol D base off k m).length = D + (2 * D + 1) * D + 1 ∧
      boxOK (2 * D + 1) D 0 (flatCol D base off k m) = true := by
  have hl : (List.replicate k (0 : ℤ) ++ unpack base off ((D + 1) * (D + 1) - k) m).length =
      (D + 1) * (D + 1) := by
    rw [List.length_append, List.length_replicate, length_unpack]; omega
  refine ⟨?_, ?_⟩
  · rw [flatCol, length_padRows _ _ _ _ (by rw [hl]; nlinarith), hl]; ring
  · exact boxOK_padRows D D 0 _ (by simp) (by rw [hl])

theorem colShape_decodeCol (D base off : ℕ) (t : ℕ × ℕ × ℕ × ℕ)
    (ht : t.1 ≤ (D + 1) * (D + 1)) : ColShape D (decodeCol D base off t) := by
  obtain ⟨h1, h2⟩ := shape_flatCol D base off t.1 t.2.2.1 ht
  obtain ⟨h3, h4⟩ := shape_flatCol D base off t.1 t.2.2.2 ht
  exact ⟨h1, h3, h2, h4⟩

theorem colShape_map_decodeCol (D base off : ℕ) (raw : List (ℕ × ℕ × ℕ × ℕ))
    (h : ∀ t ∈ raw, t.1 ≤ (D + 1) * (D + 1)) :
    ∀ t ∈ raw.map (decodeCol D base off), ColShape D t := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact colShape_decodeCol D base off s (h s hs)

/-! ### A complete certificate and its von Neumann ratio -/

section Assembly

open Matrix PolydiskSchurAglerAndHolbrook

/-- A complete integer certificate for a lower bound on `vonNeumannConstant 3`: the
sum-of-squares data of `SosCert` together with the coefficient denominator `Sq` of
`q = (P_q + i Q_q) / Sq`, the claimed supremum `M = Mnum / Mden`, graded Gaussian-integer
blocks of three operators with level denominators `scale k`, contraction factorisations, and
the top coefficient of `p(T) e₀`. -/
structure TridiskCert extends SosCert where
  /-- block width -/
  w : ℕ
  /-- denominator of the coefficients of `q` -/
  Sq : ℕ
  /-- numerator of the supremum bound -/
  Mnum : ℕ
  /-- denominator of the supremum bound -/
  Mden : ℕ
  /-- `blocks a k`: block of the operator `a` from level `k` to level `k + 1` (times `scale k`) -/
  blocks : Fin 3 → ℕ → Matrix (Fin w) (Fin w) GaussianInt
  /-- common denominator of the blocks at level `k` -/
  scale : ℕ → ℕ
  /-- contraction certificates: the factor `c` -/
  facC : Fin 3 → ℕ → ℕ
  /-- contraction certificates: the weights `d_r` -/
  facD : Fin 3 → ℕ → Fin w → ℕ
  /-- contraction certificates: the vectors `v_r` -/
  facV : Fin 3 → ℕ → Fin w → Fin w → GaussianInt
  /-- `p(T) e₀ = top / (Sq ∏ scale) · e_top` -/
  top : GaussianInt

namespace TridiskCert

variable (c : TridiskCert)

/-- The coefficients `(P_q + i Q_q) / Sq` of `p`. -/
noncomputable def cf (n : ℕ) : ℂ := ((c.qre.getD n 0 : ℂ) + c.qim.getD n 0 * I) / c.Sq

/-- The homogeneous polynomial `p` of degree `D`. -/
noncomputable def poly : MvPolynomial (Fin 3) ℂ := triPoly c.K c.D c.len c.cf

/-- The three graded operators. -/
noncomputable def ops (a : Fin 3) : Matrix (GIdx c.D c.w) (GIdx c.D c.w) ℂ :=
  gradedOp c.D c.w fun k => blockC (c.blocks a k) (c.scale k)

/-- The first basis vector of level `0` (integer form). -/
def e0Z : Fin c.w → GaussianInt := fun i => if (i : ℕ) = 0 then 1 else 0

/-- The unit vector `e₀`. -/
noncomputable def e0 : GIdx c.D c.w → ℂ := embed c.D c.w 0 fun i => (c.e0Z i : ℂ)

/-- The Gaussian-integer coefficient `P_q + i Q_q` at flat position `n`. -/
def qZ (n : ℕ) : GaussianInt := ⟨c.qre.getD n 0, c.qim.getD n 0⟩

/-- Integer value of the monomial at flat position `n` applied to `e₀`. -/
def monoZ (n : ℕ) : Fin c.w → GaussianInt :=
  climbZ (c.blocks 0) (c.D - n / c.K) (n / c.K)
    (climbZ (c.blocks 1) (c.D - n / c.K - n % c.K) (n % c.K)
      (climbZ (c.blocks 2) 0 (c.D - n / c.K - n % c.K) c.e0Z))

/-- Integer value of `Sq ∏ scale · p(T) e₀` on the top level. -/
def valueZ (i : Fin c.w) : GaussianInt :=
  ∑ n ∈ Finset.range c.len, if c.qZ n = 0 then 0 else c.qZ n * c.monoZ n i

/-- Commutation of the integer blocks. -/
def CommOK : Prop :=
  ∀ a b : Fin 3, ∀ k < c.D - 1, c.blocks a (k + 1) * c.blocks b k = c.blocks b (k + 1) * c.blocks a k

/-- Contraction certificates for all blocks. -/
def ContrOK : Prop :=
  ∀ a : Fin 3, ∀ k < c.D, FactorOK (c.blocks a k) (c.scale k) (c.facC a k) (c.facD a k) (c.facV a k)

/-- The value of `p(T) e₀`. -/
def ValueOK : Prop :=
  0 < c.w ∧ ∀ i : Fin c.w, c.valueZ i = if (i : ℕ) = 0 then c.top else 0

/-- Scalar side conditions. -/
def ScalarOK : Prop :=
  0 < c.B ∧ 0 < c.Sq ∧ 0 < c.Mnum ∧ 0 < c.Mden ∧
    c.A * c.Mden ^ 2 ≤ c.B * c.Sq ^ 2 * c.Mnum ^ 2 ∧ (∀ k < c.D, 0 < c.scale k) ∧
    homOK c.K c.D 0 c.qre = true ∧ homOK c.K c.D 0 c.qim = true

instance : Decidable c.CommOK := by unfold CommOK; infer_instance
instance : Decidable c.ContrOK := by unfold ContrOK; infer_instance
instance : Decidable c.ValueOK := by unfold ValueOK; infer_instance
instance : Decidable c.ScalarOK := by unfold ScalarOK; infer_instance

/-- The supremum bound `M`. -/
noncomputable def M : ℝ := c.Mnum / c.Mden

/-- The product of the level denominators. -/
noncomputable def scaleProd : ℝ := ∏ j ∈ Finset.range c.D, (c.scale j : ℝ)

/-- The certified von Neumann ratio `‖p(T) e₀‖ / M`. -/
noncomputable def ratio : ℝ := ‖(c.top : ℂ)‖ / (c.Sq * c.scaleProd) / c.M

theorem cf_ne_zero_imp {n : ℕ} (h : c.cf n ≠ 0) : c.qre.getD n 0 ≠ 0 ∨ c.qim.getD n 0 ≠ 0 := by
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  apply h
  rw [cf, hc.1, hc.2]; simp

theorem hom (hS : c.ScalarOK) : ∀ n < c.len, c.cf n ≠ 0 → n / c.K + n % c.K ≤ c.D := by
  intro n _ hn
  obtain ⟨-, -, -, -, -, -, h1, h2⟩ := hS
  by_contra hc
  rw [not_le] at hc
  rcases c.cf_ne_zero_imp hn with h | h
  · exact h (getD_eq_zero_of_homOK _ 0 h1 n (by simpa using hc))
  · exact h (getD_eq_zero_of_homOK _ 0 h2 n (by simpa using hc))

theorem sum_cf_mono (hshape : c.Shape) (u v : ℂ) :
    ∑ n ∈ Finset.range c.len, c.cf n * mono c.K u v n = hval c.K u v c.qre c.qim / c.Sq := by
  obtain ⟨⟨h1, h2, -, -⟩, -⟩ := hshape
  rw [hval, evTorus_ofList, evTorus_ofList, h1, h2, Finset.sum_mul, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [cf]; ring

/-- The supremum bound on the closed tridisc. -/
theorem norm_eval_poly_le (hshape : c.Shape) (Ere Eim : ℤ) (hre : c.ereZ = Ere)
    (him : c.eimZ = Eim) (β : ℕ) (rre rim : List ℤ) (hbeta : c.beta ≤ β)
    (htail : c.tailOK Ere Eim β rre rim = true) (hS : c.ScalarOK)
    (z : Fin 3 → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) : ‖MvPolynomial.eval z c.poly‖ ≤ c.M := by
  rw [poly, eval_triPoly]
  refine norm_triFun_le (c.hom hS) (fun u v hu hv => ?_) _ _ _ (hz 0) (hz 1) (hz 2)
  obtain ⟨hB, hSq, hMn, hMd, hAM, -⟩ := hS
  rw [c.sum_cf_mono hshape, norm_div, Complex.norm_natCast]
  have hsos := c.sos_bound hshape Ere Eim β rre rim hre him hbeta htail hu hv
  have hSq' : (0 : ℝ) < c.Sq := by exact_mod_cast hSq
  have hMd' : (0 : ℝ) < c.Mden := by exact_mod_cast hMd
  have hB' : (0 : ℝ) < c.B := by exact_mod_cast hB
  rw [div_le_iff₀ hSq', M, div_mul_eq_mul_div, le_div_iff₀ hMd']
  have hAM' : (c.A : ℝ) * c.Mden ^ 2 ≤ c.B * c.Sq ^ 2 * c.Mnum ^ 2 := by exact_mod_cast hAM
  have key : (‖hval c.K u v c.qre c.qim‖ * c.Mden) ^ 2 ≤ (c.Mnum * c.Sq) ^ 2 := by
    have : (c.B : ℝ) * (‖hval c.K u v c.qre c.qim‖ * c.Mden) ^ 2 ≤ c.B * (c.Mnum * c.Sq) ^ 2 := by
      nlinarith [sq_nonneg (c.Mden : ℝ)]
    exact le_of_mul_le_mul_left this hB'
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp key

theorem blockC_mul (A B : Matrix (Fin c.w) (Fin c.w) GaussianInt) (s t : ℕ) :
    blockC A s * blockC B t = fun i l => ((A * B) i l : ℂ) / (s * t) := by
  ext i l
  simp only [Matrix.mul_apply, blockC, map_sum, map_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_mul_div_comm]

theorem ops_pairwiseCommute (h : c.CommOK) : PairwiseCommute c.ops := by
  intro a b
  apply gradedOp_commute
  intro k hk
  rw [c.blockC_mul, c.blockC_mul, h a b k (by omega), mul_comm (c.scale (k + 1) : ℂ)]

theorem ops_isContraction (h : c.ContrOK) (a : Fin 3) : IsContraction (c.ops a) :=
  isContraction_gradedOp _ fun k hk => isContraction_blockC (h a k hk)

theorem vecNorm_e0 (hw : 0 < c.w) : vecNorm c.e0 = 1 := by
  have : ∑ p : GIdx c.D c.w, ‖c.e0 p‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin (c.D + 1))]
    · rw [Finset.sum_eq_single (⟨0, hw⟩ : Fin c.w)]
      · simp [e0, embed, e0Z]
      · intro b _ hb
        have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
        simp [e0, embed, e0Z, this]
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun j _ => ?_
      have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
      simp [e0, embed, this]
    · simp
  rw [vecNorm, this, Real.sqrt_one]

theorem pow_mulVec_embedZ {D w : ℕ} (Bt : ℕ → Matrix (Fin w) (Fin w) GaussianInt) (s : ℕ → ℕ)
    (k n : ℕ) (hk : k + n ≤ D) (y : Fin w → GaussianInt) (P : ℂ) :
    gradedOp D w (fun j => blockC (Bt j) (s j)) ^ n *ᵥ embed D w k (fun i => (y i : ℂ) / P) =
      embed D w (k + n) (fun i => (climbZ Bt k n y i : ℂ) /
        (P * ∏ j ∈ Finset.range n, (s (k + j) : ℂ))) := by
  have h1 : (fun i => (y i : ℂ) / P) = P⁻¹ • fun i => (y i : ℂ) := by
    funext i; simp [div_eq_inv_mul]
  rw [h1, pow_mulVec_embed _ k _ n hk, climb_smul, climb_blockC]
  funext p
  simp only [embed, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · ring
  · rfl

theorem climb_three (a b cc : ℕ) (h : cc + b + a = c.D) :
    c.ops 0 ^ a *ᵥ (c.ops 1 ^ b *ᵥ (c.ops 2 ^ cc *ᵥ c.e0)) =
      embed c.D c.w c.D fun i => (climbZ (c.blocks 0) (cc + b) a
        (climbZ (c.blocks 1) cc b (climbZ (c.blocks 2) 0 cc c.e0Z)) i : ℂ) /
          ∏ j ∈ Finset.range c.D, (c.scale j : ℂ) := by
  have he : c.e0 = embed c.D c.w 0 (fun i => (c.e0Z i : ℂ) / 1) := by
    simp only [div_one]; rfl
  rw [ops, ops, ops, he, pow_mulVec_embedZ _ _ 0 cc (by omega),
    pow_mulVec_embedZ _ _ (0 + cc) b (by omega), pow_mulVec_embedZ _ _ (0 + cc + b) a (by omega)]
  rw [show 0 + cc + b + a = c.D by omega]
  congr 1
  funext i
  simp only [zero_add, one_mul]
  congr 1
  rw [← h, Finset.prod_range_add, Finset.prod_range_add]

/-- The monomial vectors climb through the levels. -/
theorem monomial_mulVec_e0 {n : ℕ} (hn : n / c.K + n % c.K ≤ c.D) :
    c.ops 0 ^ (n / c.K) *ᵥ (c.ops 1 ^ (n % c.K) *ᵥ
      (c.ops 2 ^ (c.D - n / c.K - n % c.K) *ᵥ c.e0)) =
      embed c.D c.w c.D fun i => (c.monoZ n i : ℂ) / ∏ j ∈ Finset.range c.D, (c.scale j : ℂ) := by
  rw [c.climb_three (n / c.K) (n % c.K) (c.D - n / c.K - n % c.K) (by omega)]
  have h2 : c.D - n / c.K - n % c.K + n % c.K = c.D - n / c.K := by omega
  rw [h2]
  rfl

theorem toComplex_qZ (n : ℕ) : (c.qZ n : ℂ) = (c.qre.getD n 0 : ℂ) + c.qim.getD n 0 * I := by
  simp [qZ, GaussianInt.toComplex_def']

/-- `p(T) e₀` lies on the top level. -/
theorem polyEval_mulVec_e0 (hS : c.ScalarOK) (hC : c.CommOK) (hV : c.ValueOK) :
    polyEval c.ops c.poly *ᵥ c.e0 = embed c.D c.w c.D fun i =>
      if (i : ℕ) = 0 then (c.top : ℂ) / (c.Sq * ∏ j ∈ Finset.range c.D, (c.scale j : ℂ)) else 0 := by
  rw [poly, polyEval_triPoly_mulVec (c.ops_pairwiseCommute hC)]
  have hterm : ∀ n ∈ Finset.range c.len, c.cf n • (c.ops 0 ^ (n / c.K) *ᵥ (c.ops 1 ^ (n % c.K) *ᵥ
      (c.ops 2 ^ (c.D - n / c.K - n % c.K) *ᵥ c.e0))) =
      embed c.D c.w c.D fun i => (if c.qZ n = 0 then 0 else c.qZ n * c.monoZ n i : GaussianInt) /
        ((c.Sq : ℂ) * ∏ j ∈ Finset.range c.D, (c.scale j : ℂ)) := by
    intro n hn
    by_cases hc : c.cf n = 0
    · have hq : c.qZ n = 0 := by
        have h' : (c.qZ n : ℂ) = 0 := by
          rw [c.toComplex_qZ]
          have hSq : (c.Sq : ℂ) ≠ 0 := by exact_mod_cast hS.2.1.ne'
          simpa [cf, hSq] using hc
        exact_mod_cast GaussianInt.toComplex_injective (by simpa using h')
      rw [hc, zero_smul]
      funext p; simp [embed, hq]
    · rw [c.monomial_mulVec_e0 (c.hom hS n (Finset.mem_range.mp hn) hc), ← embed_smul]
      congr 1
      funext i
      have hq : c.qZ n ≠ 0 := by
        intro h; apply hc; rw [cf, ← c.toComplex_qZ, h]; simp
      simp only [Pi.smul_apply, smul_eq_mul, if_neg hq, map_mul, cf, ← c.toComplex_qZ]
      field_simp
  rw [Finset.sum_congr rfl hterm, ← embed_sum]
  congr 1
  funext i
  rw [Finset.sum_apply, ← Finset.sum_div]
  have := hV.2 i
  simp only [valueZ] at this
  rw [← map_sum, this]
  split_ifs <;> simp

theorem vecNorm_embed_top (z : ℂ) (hw : 0 < c.w) :
    vecNorm (embed c.D c.w c.D fun i => if (i : ℕ) = 0 then z else 0) = ‖z‖ := by
  have : ∑ p : GIdx c.D c.w, ‖(embed c.D c.w c.D fun i => if (i : ℕ) = 0 then z else 0) p‖ ^ 2 =
      ‖z‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (Fin.last c.D)]
    · rw [Finset.sum_eq_single (⟨0, hw⟩ : Fin c.w)]
      · simp [embed]
      · intro b _ hb
        have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
        simp [embed, this]
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun j _ => ?_
      have : (b : ℕ) ≠ c.D := fun h => hb (Fin.ext (by simpa using h))
      simp [embed, this]
    · simp
  rw [vecNorm, this, Real.sqrt_sq (norm_nonneg _)]

theorem scaleProd_pos (hS : c.ScalarOK) : 0 < c.scaleProd :=
  Finset.prod_pos fun j hj => by exact_mod_cast hS.2.2.2.2.2.1 j (Finset.mem_range.mp hj)

theorem M_pos (hS : c.ScalarOK) : 0 < c.M :=
  div_pos (by exact_mod_cast hS.2.2.1) (by exact_mod_cast hS.2.2.2.1)

/-- **The certified von Neumann ratio is attained.** -/
theorem ratio_mem (hshape : c.Shape) (Ere Eim : ℤ) (hre : c.ereZ = Ere)
    (him : c.eimZ = Eim) (β : ℕ) (rre rim : List ℤ) (hbeta : c.beta ≤ β)
    (htail : c.tailOK Ere Eim β rre rim = true) (hS : c.ScalarOK) (hC : c.CommOK)
    (hT : c.ContrOK) (hV : c.ValueOK) : c.ratio ∈ vonNeumannRatios 3 := by
  have hM := c.M_pos hS
  refine ⟨GIdx c.D c.w, inferInstance, inferInstance, c.ops, MvPolynomial.C ((c.M : ℂ)⁻¹) * c.poly, c.e0,
    c.ops_pairwiseCommute hC, c.ops_isContraction hT, fun z hz => ?_, (c.vecNorm_e0 hV.1).le, ?_⟩
  · rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM.le,
      inv_mul_le_iff₀ hM, mul_one]
    exact c.norm_eval_poly_le hshape Ere Eim hre him β rre rim hbeta htail hS z hz
  · rw [polyEval_C_mul (c.ops_pairwiseCommute hC), Matrix.smul_mulVec,
      c.polyEval_mulVec_e0 hS hC hV, ← embed_smul]
    have hfun : ((c.M : ℂ)⁻¹ • fun i : Fin c.w => if (i : ℕ) = 0 then
        (c.top : ℂ) / (c.Sq * ∏ j ∈ Finset.range c.D, (c.scale j : ℂ)) else 0) =
        fun i : Fin c.w => if (i : ℕ) = 0 then (c.M : ℂ)⁻¹ *
          ((c.top : ℂ) / (c.Sq * ∏ j ∈ Finset.range c.D, (c.scale j : ℂ))) else 0 := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
    rw [hfun, c.vecNorm_embed_top _ hV.1, ratio, norm_mul, norm_div, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hM.le, norm_mul, Complex.norm_natCast]
    have hP : ‖∏ j ∈ Finset.range c.D, (c.scale j : ℂ)‖ = c.scaleProd := by
      rw [scaleProd, norm_prod]; simp
    rw [hP]; ring

/-- Integer form of `rn / rd ≤ ratio`. -/
def RatioOK (rn rd : ℕ) : Prop :=
  ((rn * c.Sq * (∏ j ∈ Finset.range c.D, c.scale j) * c.Mnum : ℕ) : ℤ) ^ 2 ≤
    ((rd * c.Mden : ℕ) : ℤ) ^ 2 * (c.top.re ^ 2 + c.top.im ^ 2)

instance (rn rd : ℕ) : Decidable (c.RatioOK rn rd) := by unfold RatioOK; infer_instance

theorem le_ratio (hS : c.ScalarOK) {rn rd : ℕ} (hrd : 0 < rd) (h : c.RatioOK rn rd) :
    (rn / rd : ℝ) ≤ c.ratio := by
  have hP := c.scaleProd_pos hS
  have hSq : (0 : ℝ) < c.Sq := by exact_mod_cast hS.2.1
  have hMn : (0 : ℝ) < c.Mnum := by exact_mod_cast hS.2.2.1
  have hMd : (0 : ℝ) < c.Mden := by exact_mod_cast hS.2.2.2.1
  have hrd' : (0 : ℝ) < rd := by exact_mod_cast hrd
  have hnorm : ‖(c.top : ℂ)‖ ^ 2 = (c.top.re : ℝ) ^ 2 + (c.top.im : ℝ) ^ 2 := by
    rw [GaussianInt.toComplex_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring
  have hR : ((rn : ℝ) * c.Sq * c.scaleProd * c.Mnum) ^ 2 ≤
      ((rd : ℝ) * c.Mden) ^ 2 * ‖(c.top : ℂ)‖ ^ 2 := by
    rw [hnorm]
    have := h
    unfold RatioOK at this
    have h' : (((rn * c.Sq * (∏ j ∈ Finset.range c.D, c.scale j) * c.Mnum : ℕ) : ℤ) : ℝ) ^ 2 ≤
        (((rd * c.Mden : ℕ) : ℤ) : ℝ) ^ 2 * ((c.top.re : ℝ) ^ 2 + (c.top.im : ℝ) ^ 2) := by
      exact_mod_cast this
    simpa [scaleProd] using h'
  have hle : (rn : ℝ) * c.Sq * c.scaleProd * c.Mnum ≤ (rd : ℝ) * c.Mden * ‖(c.top : ℂ)‖ := by
    rw [← mul_pow] at hR
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hR
  have hr : c.ratio = ‖(c.top : ℂ)‖ * c.Mden / (c.Sq * c.scaleProd * c.Mnum) := by
    rw [ratio, M]; field_simp
  rw [hr, div_le_div_iff₀ hrd' (by positivity)]
  linarith

end TridiskCert

end Assembly

end GaussianIntTridiskCertificate
end OperatorTheoryNotes
