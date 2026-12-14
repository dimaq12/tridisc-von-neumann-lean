import Mathlib
import OperatorTheoryNotes.PolydiskSchurAglerAndHolbrook
import OperatorTheoryNotes.HolbrookDeformedQuadratic

/-!
# A homogeneous cubic with von Neumann ratio at least `5/4` on the tridisc

Let `w = (-3 + 48 i)/25`, `c = (86 + 43 i)/50` and
`p(z) = z₁³ + z₂³ + z₃³ + w (z₁²z₂ + z₂²z₃) + w̄ (z₁z₂² + z₂z₃²) + c z₁²z₃ + c̄ z₁z₃²`
(`cubicPoly`, `cubicMv`, homogeneous of degree `3`).

* **Supremum bound.** `sup_{𝔻̄³} |p| ≤ 67/10` (`norm_cubicPoly_le`).  By homogeneity and the
  maximum modulus principle it suffices to bound `|p(u, v, 1)|` on the two-torus; there
  `(67/10)² - |p(u, v, 1)|² = Σₖ dₖ |hₖ(u, v)|² + r(u, v)` with sixteen explicit polynomials
  `hₖ` of bidegree `≤ (3, 3)`, rational weights `dₖ > 0`, and a remainder `r` whose constant term
  dominates the sum of the moduli of its other coefficients (`key_identity`, `sosSum_re_nonneg`,
  `remCore_re_nonneg`).  All coefficients are Gaussian rationals; the identity is checked by
  `linear_combination` modulo `u ū = v v̄ = 1`, `i² = -1`.
* **Operators.** Three explicit commuting contractions `opT 0, opT 1, opT 2` on
  `ℂ⁸ = ℂ ⊕ ℂ³ ⊕ ℂ³ ⊕ ℂ` (graded weighted shifts with Gaussian-rational entries):
  commutation by direct computation, contractivity through exact certificates
  `1 - Tᴴ T = Bᴴ diag(d) B` with `d ≥ 0` (`isContraction_opT`).
* **Value.** `p(T) e₀ = valC · e₇` exactly (`polyEval_cubicMv_vecE0`) with
  `‖valC‖ ≥ 335/40`, hence the von Neumann ratio `‖valC‖ / (67/10) ≥ 5/4`
  (`five_fourths_le_cubic_ratio`).

Consequently `C(3) = vonNeumannConstant 3 ≥ 5/4` (`vonNeumannConstant_three_ge_five_fourths`)
and `C(3m) ≥ (5/4)^m`.  The bound `5/4` exceeds the degree-two value
`(1/3) √((35 + 13√13)/6) ≈ 1.23132` of Grinshpan, Kaliuzhnyi-Verbovetskyi and Woerdeman
(`sqrt13Ratio_lt_five_fourths`), which Hartz (Math. Ann. 2024) quotes as the best known lower
bound; we are not aware of a larger published lower bound, but have not made an exhaustive
literature search.  The data were found by a semidefinite search over Gram matrices of graded
nilpotent cyclic modules (numerical optimum over `w, c ∈ ℂ` ≈ 1.2573, degree-4
search ≈ 1.2748; numerical only, not formalized).  Whether `C(3) < ∞` remains OPEN.
-/

namespace OperatorTheoryNotes
namespace TridiskLargeDegreeProbe

open PolydiskSchurAglerAndHolbrook Matrix MvPolynomial Complex
open scoped ENNReal ComplexConjugate ComplexOrder

noncomputable section

set_option linter.unusedSimpArgs false

/-- The cubic `p(z) = z₁³ + z₂³ + z₃³ + w (z₁²z₂ + z₂²z₃) + w̄ (z₁z₂² + z₂z₃²) + c z₁²z₃ + c̄ z₁z₃²`
with `w = (-3 + 48 i)/25`, `c = (86 + 43 i)/50`. -/
def cubicPoly (z₁ z₂ z₃ : ℂ) : ℂ :=
  z₁ ^ 3 + z₂ ^ 3 + z₃ ^ 3 + ((-3/25 : ℂ) + 48/25 * I) * (z₁ ^ 2 * z₂ + z₂ ^ 2 * z₃)
    + ((-3/25 : ℂ) - 48/25 * I) * (z₁ * z₂ ^ 2 + z₂ * z₃ ^ 2)
    + ((43/25 : ℂ) + 43/50 * I) * (z₁ ^ 2 * z₃) + ((43/25 : ℂ) - 43/50 * I) * (z₁ * z₃ ^ 2)

/-- The dehomogenized cubic with conjugated coefficients, `\overline{p}(x, y, 1)`. -/
def cubicBar (x y : ℂ) : ℂ :=
  x ^ 3 + y ^ 3 + 1 + ((-3/25 : ℂ) - 48/25 * I) * (x ^ 2 * y + y ^ 2)
    + ((-3/25 : ℂ) + 48/25 * I) * (x * y ^ 2 + y)
    + ((43/25 : ℂ) - 43/50 * I) * x ^ 2 + ((43/25 : ℂ) + 43/50 * I) * x

theorem cubicBar_conj (u v : ℂ) : cubicBar (conj u) (conj v) = conj (cubicPoly u v 1) := by
  simp only [cubicBar, cubicPoly, map_add, map_sub, map_mul, map_pow, map_one, map_div₀,
    map_neg, map_ofNat, conj_I]
  ring

/-! ### A sum-of-squares certificate on the two-torus -/

/-- Certificate polynomial `h_0`. -/
def sosH0 (u v : ℂ) : ℂ :=
  (1 : ℂ)
    + ((5677/5000 : ℂ) + 809/2500 * I) * v
    + ((-1289/2500 : ℂ) - 2693/10000 * I) * v ^ 2
    + ((153/5000 : ℂ) + 5137/5000 * I) * v ^ 3
    + ((-8363/10000 : ℂ) - 8483/10000 * I) * u
    + ((-493/2500 : ℂ) - 1887/5000 * I) * u * v
    + ((2579/10000 : ℂ) + 2843/5000 * I) * u * v ^ 2
    + ((2227/10000 : ℂ) + 4591/5000 * I) * u * v ^ 3
    + ((181/5000 : ℂ) - 5709/10000 * I) * u ^ 2
    + ((2407/10000 : ℂ) - 5473/10000 * I) * u ^ 2 * v
    + ((557/1250 : ℂ) - 387/500 * I) * u ^ 2 * v ^ 2
    + ((1/5000 : ℂ) - 517/500 * I) * u ^ 3
    + ((-369/400 : ℂ) + 627/2500 * I) * u ^ 3 * v

/-- `h_0` with conjugated coefficients. -/
def sosHB0 (x y : ℂ) : ℂ :=
  (1 : ℂ)
    + ((5677/5000 : ℂ) - 809/2500 * I) * y
    + ((-1289/2500 : ℂ) + 2693/10000 * I) * y ^ 2
    + ((153/5000 : ℂ) - 5137/5000 * I) * y ^ 3
    + ((-8363/10000 : ℂ) + 8483/10000 * I) * x
    + ((-493/2500 : ℂ) + 1887/5000 * I) * x * y
    + ((2579/10000 : ℂ) - 2843/5000 * I) * x * y ^ 2
    + ((2227/10000 : ℂ) - 4591/5000 * I) * x * y ^ 3
    + ((181/5000 : ℂ) + 5709/10000 * I) * x ^ 2
    + ((2407/10000 : ℂ) + 5473/10000 * I) * x ^ 2 * y
    + ((557/1250 : ℂ) + 387/500 * I) * x ^ 2 * y ^ 2
    + ((1/5000 : ℂ) + 517/500 * I) * x ^ 3
    + ((-369/400 : ℂ) - 627/2500 * I) * x ^ 3 * y

theorem sosHB0_conj (u v : ℂ) : sosHB0 (conj u) (conj v) = conj (sosH0 u v) := by
  simp only [sosHB0, sosH0, map_add, map_sub, map_mul, map_pow, map_one, map_div₀, map_neg,
    map_ofNat, conj_I]
  ring

/-- Certificate polynomial `h_1`. -/
def sosH1 (u v : ℂ) : ℂ :=
  (1 : ℂ) * v
    + ((11/200 : ℂ) + 19/250 * I) * v ^ 2
    + ((811/5000 : ℂ) + 1111/2500 * I) * v ^ 3
    + ((663/2000 : ℂ) + 459/10000 * I) * u
    + ((-2299/10000 : ℂ) + 137/1250 * I) * u * v
    + ((-117/2000 : ℂ) - 3453/10000 * I) * u * v ^ 2
    + ((63/1250 : ℂ) + 6769/10000 * I) * u * v ^ 3
    + ((-101/400 : ℂ) - 219/200 * I) * u ^ 2
    + ((-159/10000 : ℂ) - 661/1250 * I) * u ^ 2 * v
    + ((-119/500 : ℂ) + 127/10000 * I) * u ^ 2 * v ^ 2
    + ((-11/100 : ℂ) + 1911/10000 * I) * u ^ 2 * v ^ 3
    + ((-361/10000 : ℂ) - 5363/10000 * I) * u ^ 3
    + ((-4361/10000 : ℂ) + 1113/10000 * I) * u ^ 3 * v
    + ((2277/5000 : ℂ) - 619/5000 * I) * u ^ 3 * v ^ 2

/-- `h_1` with conjugated coefficients. -/
def sosHB1 (x y : ℂ) : ℂ :=
  (1 : ℂ) * y
    + ((11/200 : ℂ) - 19/250 * I) * y ^ 2
    + ((811/5000 : ℂ) - 1111/2500 * I) * y ^ 3
    + ((663/2000 : ℂ) - 459/10000 * I) * x
    + ((-2299/10000 : ℂ) - 137/1250 * I) * x * y
    + ((-117/2000 : ℂ) + 3453/10000 * I) * x * y ^ 2
    + ((63/1250 : ℂ) - 6769/10000 * I) * x * y ^ 3
    + ((-101/400 : ℂ) + 219/200 * I) * x ^ 2
    + ((-159/10000 : ℂ) + 661/1250 * I) * x ^ 2 * y
    + ((-119/500 : ℂ) - 127/10000 * I) * x ^ 2 * y ^ 2
    + ((-11/100 : ℂ) - 1911/10000 * I) * x ^ 2 * y ^ 3
    + ((-361/10000 : ℂ) + 5363/10000 * I) * x ^ 3
    + ((-4361/10000 : ℂ) - 1113/10000 * I) * x ^ 3 * y
    + ((2277/5000 : ℂ) + 619/5000 * I) * x ^ 3 * y ^ 2

theorem sosHB1_conj (u v : ℂ) : sosHB1 (conj u) (conj v) = conj (sosH1 u v) := by
  simp only [sosHB1, sosH1, map_add, map_sub, map_mul, map_pow, map_one, map_div₀, map_neg,
    map_ofNat, conj_I]
  ring

/-- Certificate polynomial `h_2`. -/
def sosH2 (u v : ℂ) : ℂ :=
  (1 : ℂ) * v ^ 2
    + ((7/125 : ℂ) - 257/1000 * I) * v ^ 3
    + ((4453/10000 : ℂ) + 29/200 * I) * u
    + ((126/625 : ℂ) + 13/125 * I) * u * v
    + ((-1511/5000 : ℂ) - 1713/10000 * I) * u * v ^ 2
    + ((-837/2500 : ℂ) - 5767/10000 * I) * u * v ^ 3
    + ((7/2000 : ℂ) + 1741/10000 * I) * u ^ 2
    + ((-121/625 : ℂ) - 2421/10000 * I) * u ^ 2 * v
    + ((-1517/10000 : ℂ) - 1547/5000 * I) * u ^ 2 * v ^ 2
    + ((197/2500 : ℂ) - 787/2000 * I) * u ^ 2 * v ^ 3
    + ((23/1000 : ℂ) + 4987/10000 * I) * u ^ 3
    + ((329/2500 : ℂ) - 463/1250 * I) * u ^ 3 * v
    + ((-723/2500 : ℂ) + 1243/10000 * I) * u ^ 3 * v ^ 2
    + ((-477/5000 : ℂ) + 259/10000 * I) * u ^ 3 * v ^ 3

/-- `h_2` with conjugated coefficients. -/
def sosHB2 (x y : ℂ) : ℂ :=
  (1 : ℂ) * y ^ 2
    + ((7/125 : ℂ) + 257/1000 * I) * y ^ 3
    + ((4453/10000 : ℂ) - 29/200 * I) * x
    + ((126/625 : ℂ) - 13/125 * I) * x * y
    + ((-1511/5000 : ℂ) + 1713/10000 * I) * x * y ^ 2
    + ((-837/2500 : ℂ) + 5767/10000 * I) * x * y ^ 3
    + ((7/2000 : ℂ) - 1741/10000 * I) * x ^ 2
    + ((-121/625 : ℂ) + 2421/10000 * I) * x ^ 2 * y
    + ((-1517/10000 : ℂ) + 1547/5000 * I) * x ^ 2 * y ^ 2
    + ((197/2500 : ℂ) + 787/2000 * I) * x ^ 2 * y ^ 3
    + ((23/1000 : ℂ) - 4987/10000 * I) * x ^ 3
    + ((329/2500 : ℂ) + 463/1250 * I) * x ^ 3 * y
    + ((-723/2500 : ℂ) - 1243/10000 * I) * x ^ 3 * y ^ 2
    + ((-477/5000 : ℂ) - 259/10000 * I) * x ^ 3 * y ^ 3

theorem sosHB2_conj (u v : ℂ) : sosHB2 (conj u) (conj v) = conj (sosH2 u v) := by
  simp only [sosHB2, sosH2, map_add, map_sub, map_mul, map_pow, map_one, map_div₀, map_neg,
    map_ofNat, conj_I]
  ring

/-- Certificate polynomial `h_3`. -/
def sosH3 (u v : ℂ) : ℂ :=
  (1 : ℂ) * v ^ 3
    + ((-3481/10000 : ℂ) + 573/5000 * I) * u
    + ((2439/5000 : ℂ) - 3693/10000 * I) * u * v
    + ((1901/10000 : ℂ) + 587/5000 * I) * u * v ^ 2
    + ((-389/2000 : ℂ) - 96/625 * I) * u * v ^ 3
    + ((-543/2000 : ℂ) - 749/2000 * I) * u ^ 2
    + ((-3593/10000 : ℂ) - 3183/10000 * I) * u ^ 2 * v
    + ((-2857/10000 : ℂ) - 1669/10000 * I) * u ^ 2 * v ^ 2
    + ((1423/10000 : ℂ) + 3619/10000 * I) * u ^ 2 * v ^ 3
    + ((-3839/10000 : ℂ) - 7/5000 * I) * u ^ 3
    + ((-177/1250 : ℂ) + 1451/2500 * I) * u ^ 3 * v
    + ((-161/10000 : ℂ) - 3149/10000 * I) * u ^ 3 * v ^ 2
    + ((51/2500 : ℂ) - 1423/10000 * I) * u ^ 3 * v ^ 3

/-- `h_3` with conjugated coefficients. -/
def sosHB3 (x y : ℂ) : ℂ :=
  (1 : ℂ) * y ^ 3
    + ((-3481/10000 : ℂ) - 573/5000 * I) * x
    + ((2439/5000 : ℂ) + 3693/10000 * I) * x * y
    + ((1901/10000 : ℂ) - 587/5000 * I) * x * y ^ 2
    + ((-389/2000 : ℂ) + 96/625 * I) * x * y ^ 3
    + ((-543/2000 : ℂ) + 749/2000 * I) * x ^ 2
    + ((-3593/10000 : ℂ) + 3183/10000 * I) * x ^ 2 * y
    + ((-2857/10000 : ℂ) + 1669/10000 * I) * x ^ 2 * y ^ 2
    + ((1423/10000 : ℂ) - 3619/10000 * I) * x ^ 2 * y ^ 3
    + ((-3839/10000 : ℂ) + 7/5000 * I) * x ^ 3
    + ((-177/1250 : ℂ) - 1451/2500 * I) * x ^ 3 * y
    + ((-161/10000 : ℂ) + 3149/10000 * I) * x ^ 3 * y ^ 2
    + ((51/2500 : ℂ) + 1423/10000 * I) * x ^ 3 * y ^ 3

theorem sosHB3_conj (u v : ℂ) : sosHB3 (conj u) (conj v) = conj (sosH3 u v) := by
  simp only [sosHB3, sosH3, map_add, map_sub, map_mul, map_pow, map_one, map_div₀, map_neg,
    map_ofNat, conj_I]
  ring

/-- Certificate polynomial `h_4`. -/
def sosH4 (u v : ℂ) : ℂ :=
  (1 : ℂ) * u
    + ((393/500 : ℂ) + 1711/5000 * I) * u * v
    + ((2477/10000 : ℂ) + 181/5000 * I) * u * v ^ 2
    + ((-183/5000 : ℂ) + 3181/10000 * I) * u * v ^ 3
    + ((-1293/2500 : ℂ) - 3731/10000 * I) * u ^ 2
    + ((-957/2000 : ℂ) - 4133/10000 * I) * u ^ 2 * v
    + ((-73/2500 : ℂ) + 6541/10000 * I) * u ^ 2 * v ^ 2
    + ((-203/2000 : ℂ) + 853/1250 * I) * u ^ 2 * v ^ 3
    + ((-2509/10000 : ℂ) - 2061/10000 * I) * u ^ 3
    + ((1297/10000 : ℂ) - 437/2500 * I) * u ^ 3 * v
    + ((143/500 : ℂ) - 7489/10000 * I) * u ^ 3 * v ^ 2
    + ((3453/5000 : ℂ) - 1749/2500 * I) * u ^ 3 * v ^ 3

/-- `h_4` with conjugated coefficients. -/
def sosHB4 (x y : ℂ) : ℂ :=
  (1 : ℂ) * x
    + ((393/500 : ℂ) - 1711/5000 * I) * x * y
    + ((2477/10000 : ℂ) - 181/5000 * I) * x * y ^ 2
    + ((-183/5000 : ℂ) - 3181/10000 * I) * x * y ^ 3
    + ((-1293/2500 : ℂ) + 3731/10000 * I) * x ^ 2
    + ((-957/2000 : ℂ) + 4133/10000 * I) * x ^ 2 * y
    + ((-73/2500 : ℂ) - 6541/10000 * I) * x ^ 2 * y ^ 2
    + ((-203/2000 : ℂ) - 853/1250 * I) * x ^ 2 * y ^ 3
    + ((-2509/10000 : ℂ) + 2061/10000 * I) * x ^ 3
    + ((1297/10000 : ℂ) + 437/2500 * I) * x ^ 3 * y
    + ((143/500 : ℂ) + 7489/10000 * I) * x ^ 3 * y ^ 2
    + ((3453/5000 : ℂ) + 1749/2500 * I) * x ^ 3 * y ^ 3

theorem sosHB4_conj (u v : ℂ) : sosHB4 (conj u) (conj v) = conj (sosH4 u v) := by
  simp only [sosHB4, sosH4, map_add, map_sub, map_mul, map_pow, map_one, map_div₀, map_neg,
    map_ofNat, conj_I]
  ring

/-- Certificate polynomial `h_5`. -/
def sosH5 (u v : ℂ) : ℂ :=
  (1 : ℂ) * u * v
    + ((8673/10000 : ℂ) + 783/2500 * I) * u * v ^ 2
    + ((209/2500 : ℂ) - 313/2500 * I) * u * v ^ 3
    + ((8473/10000 : ℂ) + 4727/10000 * I) * u ^ 2
    + ((-236/625 : ℂ) + 1459/5000 * I) * u ^ 2 * v
    + ((-2161/5000 : ℂ) - 7809/10000 * I) * u ^ 2 * v ^ 2
    + ((-277/2000 : ℂ) + 397/5000 * I) * u ^ 2 * v ^ 3
    + ((-4881/10000 : ℂ) - 8611/10000 * I) * u ^ 3
    + ((-1399/10000 : ℂ) - 4443/5000 * I) * u ^ 3 * v
    + ((-1417/10000 : ℂ) - 7/5000 * I) * u ^ 3 * v ^ 2
    + ((97/10000 : ℂ) + 37/10000 * I) * u ^ 3 * v ^ 3

/-- `h_5` with conjugated coefficients. -/
def sosHB5 (x y : ℂ) : ℂ :=
  (1 : ℂ) * x * y
    + ((8673/10000 : ℂ) - 783/2500 * I) * x * y ^ 2
    + ((209/2500 : ℂ) + 313/2500 * I) * x * y ^ 3
    + ((8473/10000 : ℂ) - 4727/10000 * I) * x ^ 2
    + ((-236/625 : ℂ) - 1459/5000 * I) * x ^ 2 * y
    + ((-2161/5000 : ℂ) + 7809/10000 * I) * x ^ 2 * y ^ 2
    + ((-277/2000 : ℂ) - 397/5000 * I) * x ^ 2 * y ^ 3
    + ((-4881/10000 : ℂ) + 8611/10000 * I) * x ^ 3
    + ((-1399/10000 : ℂ) + 4443/5000 * I) * x ^ 3 * y
    + ((-1417/10000 : ℂ) + 7/5000 * I) * x ^ 3 * y ^ 2
    + ((97/10000 : ℂ) - 37/10000 * I) * x ^ 3 * y ^ 3

theorem sosHB5_conj (u v : ℂ) : sosHB5 (conj u) (conj v) = conj (sosH5 u v) := by
  simp only [sosHB5, sosH5, map_add, map_sub, map_mul, map_pow, map_one, map_div₀, map_neg,
    map_ofNat, conj_I]
  ring

/-- Certificate polynomial `h_6`. -/
def sosH6 (u v : ℂ) : ℂ :=
  (1 : ℂ) * u * v ^ 2
    + ((8377/10000 : ℂ) + 4467/10000 * I) * u * v ^ 3
    + ((71/2000 : ℂ) - 3/2000 * I) * u ^ 2
    + ((1741/2000 : ℂ) + 4443/10000 * I) * u ^ 2 * v
    + ((-81/200 : ℂ) + 3807/10000 * I) * u ^ 2 * v ^ 2
    + ((-973/2000 : ℂ) - 8411/10000 * I) * u ^ 2 * v ^ 3
    + ((7/2500 : ℂ) - 9/2500 * I) * u ^ 3
    + ((-5149/10000 : ℂ) - 211/250 * I) * u ^ 3 * v
    + ((-36/625 : ℂ) - 588/625 * I) * u ^ 3 * v ^ 2
    + ((-14/625 : ℂ) - 1/5000 * I) * u ^ 3 * v ^ 3

/-- `h_6` with conjugated coefficients. -/
def sosHB6 (x y : ℂ) : ℂ :=
  (1 : ℂ) * x * y ^ 2
    + ((8377/10000 : ℂ) - 4467/10000 * I) * x * y ^ 3
    + ((71/2000 : ℂ) + 3/2000 * I) * x ^ 2
    + ((1741/2000 : ℂ) - 4443/10000 * I) * x ^ 2 * y
    + ((-81/200 : ℂ) - 3807/10000 * I) * x ^ 2 * y ^ 2
    + ((-973/2000 : ℂ) + 8411/10000 * I) * x ^ 2 * y ^ 3
    + ((7/2500 : ℂ) + 9/2500 * I) * x ^ 3
    + ((-5149/10000 : ℂ) + 211/250 * I) * x ^ 3 * y
    + ((-36/625 : ℂ) + 588/625 * I) * x ^ 3 * y ^ 2
    + ((-14/625 : ℂ) + 1/5000 * I) * x ^ 3 * y ^ 3

theorem sosHB6_conj (u v : ℂ) : sosHB6 (conj u) (conj v) = conj (sosH6 u v) := by
  simp only [sosHB6, sosH6, map_add, map_sub, map_mul, map_pow, map_one, map_div₀, map_neg,
    map_ofNat, conj_I]
  ring

/-- Certificate polynomial `h_7`. -/
def sosH7 (u v : ℂ) : ℂ :=
  (1 : ℂ) * u * v ^ 3
    + ((-4871/10000 : ℂ) + 1473/5000 * I) * u ^ 2
    + ((657/2500 : ℂ) - 377/10000 * I) * u ^ 2 * v
    + ((1109/2000 : ℂ) + 356/625 * I) * u ^ 2 * v ^ 2
    + ((-2879/10000 : ℂ) - 3749/10000 * I) * u ^ 2 * v ^ 3
    + ((151/2500 : ℂ) + 871/10000 * I) * u ^ 3
    + ((8/625 : ℂ) - 9/100 * I) * u ^ 3 * v
    + ((-4159/10000 : ℂ) - 317/400 * I) * u ^ 3 * v ^ 2
    + ((-21/2000 : ℂ) - 729/10000 * I) * u ^ 3 * v ^ 3

/-- `h_7` with conjugated coefficients. -/
def sosHB7 (x y : ℂ) : ℂ :=
  (1 : ℂ) * x * y ^ 3
    + ((-4871/10000 : ℂ) - 1473/5000 * I) * x ^ 2
    + ((657/2500 : ℂ) + 377/10000 * I) * x ^ 2 * y
    + ((1109/2000 : ℂ) - 356/625 * I) * x ^ 2 * y ^ 2
    + ((-2879/10000 : ℂ) + 3749/10000 * I) * x ^ 2 * y ^ 3
    + ((151/2500 : ℂ) - 871/10000 * I) * x ^ 3
    + ((8/625 : ℂ) + 9/100 * I) * x ^ 3 * y
    + ((-4159/10000 : ℂ) + 317/400 * I) * x ^ 3 * y ^ 2
    + ((-21/2000 : ℂ) + 729/10000 * I) * x ^ 3 * y ^ 3

theorem sosHB7_conj (u v : ℂ) : sosHB7 (conj u) (conj v) = conj (sosH7 u v) := by
  simp only [sosHB7, sosH7, map_add, map_sub, map_mul, map_pow, map_one, map_div₀, map_neg,
    map_ofNat, conj_I]
  ring

/-- Certificate polynomial `h_8`. -/
def sosH8 (u v : ℂ) : ℂ :=
  (1 : ℂ) * u ^ 2
    + ((1127/2500 : ℂ) + 6533/10000 * I) * u ^ 2 * v
    + ((511/5000 : ℂ) - 673/10000 * I) * u ^ 2 * v ^ 2
    + ((481/2000 : ℂ) + 3/10000 * I) * u ^ 2 * v ^ 3
    + ((-983/5000 : ℂ) - 19/100 * I) * u ^ 3
    + ((-167/5000 : ℂ) - 2527/10000 * I) * u ^ 3 * v
    + ((793/5000 : ℂ) + 5457/10000 * I) * u ^ 3 * v ^ 2
    + ((-4443/10000 : ℂ) + 901/2500 * I) * u ^ 3 * v ^ 3

/-- `h_8` with conjugated coefficients. -/
def sosHB8 (x y : ℂ) : ℂ :=
  (1 : ℂ) * x ^ 2
    + ((1127/2500 : ℂ) - 6533/10000 * I) * x ^ 2 * y
    + ((511/5000 : ℂ) + 673/10000 * I) * x ^ 2 * y ^ 2
    + ((481/2000 : ℂ) - 3/10000 * I) * x ^ 2 * y ^ 3
    + ((-983/5000 : ℂ) + 19/100 * I) * x ^ 3
    + ((-167/5000 : ℂ) + 2527/10000 * I) * x ^ 3 * y
    + ((793/5000 : ℂ) - 5457/10000 * I) * x ^ 3 * y ^ 2
    + ((-4443/10000 : ℂ) - 901/2500 * I) * x ^ 3 * y ^ 3

theorem sosHB8_conj (u v : ℂ) : sosHB8 (conj u) (conj v) = conj (sosH8 u v) := by
  simp only [sosHB8, sosH8, map_add, map_sub, map_mul, map_pow, map_one, map_div₀, map_neg,
    map_ofNat, conj_I]
  ring

/-- Certificate polynomial `h_9`. -/
def sosH9 (u v : ℂ) : ℂ :=
  (1 : ℂ) * u ^ 2 * v
    + ((1091/2500 : ℂ) + 1273/2000 * I) * u ^ 2 * v ^ 2
    + ((71/2500 : ℂ) + 217/5000 * I) * u ^ 2 * v ^ 3
    + ((637/2000 : ℂ) + 629/1000 * I) * u ^ 3
    + ((-787/2500 : ℂ) + 2509/10000 * I) * u ^ 3 * v
    + ((123/2000 : ℂ) - 771/10000 * I) * u ^ 3 * v ^ 2
    + ((689/10000 : ℂ) + 93/1250 * I) * u ^ 3 * v ^ 3

/-- `h_9` with conjugated coefficients. -/
def sosHB9 (x y : ℂ) : ℂ :=
  (1 : ℂ) * x ^ 2 * y
    + ((1091/2500 : ℂ) - 1273/2000 * I) * x ^ 2 * y ^ 2
    + ((71/2500 : ℂ) - 217/5000 * I) * x ^ 2 * y ^ 3
    + ((637/2000 : ℂ) - 629/1000 * I) * x ^ 3
    + ((-787/2500 : ℂ) - 2509/10000 * I) * x ^ 3 * y
    + ((123/2000 : ℂ) + 771/10000 * I) * x ^ 3 * y ^ 2
    + ((689/10000 : ℂ) - 93/1250 * I) * x ^ 3 * y ^ 3

theorem sosHB9_conj (u v : ℂ) : sosHB9 (conj u) (conj v) = conj (sosH9 u v) := by
  simp only [sosHB9, sosH9, map_add, map_sub, map_mul, map_pow, map_one, map_div₀, map_neg,
    map_ofNat, conj_I]
  ring

/-- Certificate polynomial `h_10`. -/
def sosH10 (u v : ℂ) : ℂ :=
  (1 : ℂ) * u ^ 2 * v ^ 2
    + ((3273/10000 : ℂ) + 5819/10000 * I) * u ^ 2 * v ^ 3
    + ((807/10000 : ℂ) - 41/400 * I) * u ^ 3
    + ((983/2500 : ℂ) + 203/400 * I) * u ^ 3 * v
    + ((-3597/10000 : ℂ) + 1077/10000 * I) * u ^ 3 * v ^ 2
    + ((-309/10000 : ℂ) - 423/2500 * I) * u ^ 3 * v ^ 3

/-- `h_10` with conjugated coefficients. -/
def sosHB10 (x y : ℂ) : ℂ :=
  (1 : ℂ) * x ^ 2 * y ^ 2
    + ((3273/10000 : ℂ) - 5819/10000 * I) * x ^ 2 * y ^ 3
    + ((807/10000 : ℂ) + 41/400 * I) * x ^ 3
    + ((983/2500 : ℂ) - 203/400 * I) * x ^ 3 * y
    + ((-3597/10000 : ℂ) - 1077/10000 * I) * x ^ 3 * y ^ 2
    + ((-309/10000 : ℂ) + 423/2500 * I) * x ^ 3 * y ^ 3

theorem sosHB10_conj (u v : ℂ) : sosHB10 (conj u) (conj v) = conj (sosH10 u v) := by
  simp only [sosHB10, sosH10, map_add, map_sub, map_mul, map_pow, map_one, map_div₀, map_neg,
    map_ofNat, conj_I]
  ring

/-- Certificate polynomial `h_11`. -/
def sosH11 (u v : ℂ) : ℂ :=
  (1 : ℂ) * u ^ 2 * v ^ 3
    + ((-1903/10000 : ℂ) + 1333/5000 * I) * u ^ 3
    + ((293/1000 : ℂ) - 257/10000 * I) * u ^ 3 * v
    + ((39/100 : ℂ) + 2157/5000 * I) * u ^ 3 * v ^ 2
    + ((891/10000 : ℂ) - 1389/5000 * I) * u ^ 3 * v ^ 3

/-- `h_11` with conjugated coefficients. -/
def sosHB11 (x y : ℂ) : ℂ :=
  (1 : ℂ) * x ^ 2 * y ^ 3
    + ((-1903/10000 : ℂ) - 1333/5000 * I) * x ^ 3
    + ((293/1000 : ℂ) + 257/10000 * I) * x ^ 3 * y
    + ((39/100 : ℂ) - 2157/5000 * I) * x ^ 3 * y ^ 2
    + ((891/10000 : ℂ) + 1389/5000 * I) * x ^ 3 * y ^ 3

theorem sosHB11_conj (u v : ℂ) : sosHB11 (conj u) (conj v) = conj (sosH11 u v) := by
  simp only [sosHB11, sosH11, map_add, map_sub, map_mul, map_pow, map_one, map_div₀, map_neg,
    map_ofNat, conj_I]
  ring

/-- Certificate polynomial `h_12`. -/
def sosH12 (u v : ℂ) : ℂ :=
  (1 : ℂ) * u ^ 3
    + ((843/1000 : ℂ) + 683/1250 * I) * u ^ 3 * v
    + ((333/500 : ℂ) + 4891/10000 * I) * u ^ 3 * v ^ 2
    + ((2333/10000 : ℂ) + 3949/10000 * I) * u ^ 3 * v ^ 3

/-- `h_12` with conjugated coefficients. -/
def sosHB12 (x y : ℂ) : ℂ :=
  (1 : ℂ) * x ^ 3
    + ((843/1000 : ℂ) - 683/1250 * I) * x ^ 3 * y
    + ((333/500 : ℂ) - 4891/10000 * I) * x ^ 3 * y ^ 2
    + ((2333/10000 : ℂ) - 3949/10000 * I) * x ^ 3 * y ^ 3

theorem sosHB12_conj (u v : ℂ) : sosHB12 (conj u) (conj v) = conj (sosH12 u v) := by
  simp only [sosHB12, sosH12, map_add, map_sub, map_mul, map_pow, map_one, map_div₀, map_neg,
    map_ofNat, conj_I]
  ring

/-- Certificate polynomial `h_13`. -/
def sosH13 (u v : ℂ) : ℂ :=
  (1 : ℂ) * u ^ 3 * v
    + ((5599/10000 : ℂ) + 103/400 * I) * u ^ 3 * v ^ 2
    + ((291/1000 : ℂ) + 49/200 * I) * u ^ 3 * v ^ 3

/-- `h_13` with conjugated coefficients. -/
def sosHB13 (x y : ℂ) : ℂ :=
  (1 : ℂ) * x ^ 3 * y
    + ((5599/10000 : ℂ) - 103/400 * I) * x ^ 3 * y ^ 2
    + ((291/1000 : ℂ) - 49/200 * I) * x ^ 3 * y ^ 3

theorem sosHB13_conj (u v : ℂ) : sosHB13 (conj u) (conj v) = conj (sosH13 u v) := by
  simp only [sosHB13, sosH13, map_add, map_sub, map_mul, map_pow, map_one, map_div₀, map_neg,
    map_ofNat, conj_I]
  ring

/-- Certificate polynomial `h_14`. -/
def sosH14 (u v : ℂ) : ℂ :=
  (1 : ℂ) * u ^ 3 * v ^ 2
    + ((3019/10000 : ℂ) + 763/2500 * I) * u ^ 3 * v ^ 3

/-- `h_14` with conjugated coefficients. -/
def sosHB14 (x y : ℂ) : ℂ :=
  (1 : ℂ) * x ^ 3 * y ^ 2
    + ((3019/10000 : ℂ) - 763/2500 * I) * x ^ 3 * y ^ 3

theorem sosHB14_conj (u v : ℂ) : sosHB14 (conj u) (conj v) = conj (sosH14 u v) := by
  simp only [sosHB14, sosH14, map_add, map_sub, map_mul, map_pow, map_one, map_div₀, map_neg,
    map_ofNat, conj_I]
  ring

/-- Certificate polynomial `h_15`. -/
def sosH15 (u v : ℂ) : ℂ :=
  (1 : ℂ) * u ^ 3 * v ^ 3

/-- `h_15` with conjugated coefficients. -/
def sosHB15 (x y : ℂ) : ℂ :=
  (1 : ℂ) * x ^ 3 * y ^ 3

theorem sosHB15_conj (u v : ℂ) : sosHB15 (conj u) (conj v) = conj (sosH15 u v) := by
  simp only [sosHB15, sosH15, map_add, map_sub, map_mul, map_pow, map_one, map_div₀, map_neg,
    map_ofNat, conj_I]

/-- The sum-of-squares part of the certificate. -/
def sosSum (u v x y : ℂ) : ℂ :=
  ((18297/100000 : ℝ) : ℂ) * (sosH0 u v * sosHB0 x y)
    + ((18531/25000 : ℝ) : ℂ) * (sosH1 u v * sosHB1 x y)
    + ((884591/500000 : ℝ) : ℂ) * (sosH2 u v * sosHB2 x y)
    + ((1042413/1000000 : ℝ) : ℂ) * (sosH3 u v * sosHB3 x y)
    + ((33631/250000 : ℝ) : ℂ) * (sosH4 u v * sosHB4 x y)
    + ((497453/1000000 : ℝ) : ℂ) * (sosH5 u v * sosHB5 x y)
    + ((224519/500000 : ℝ) : ℂ) * (sosH6 u v * sosHB6 x y)
    + ((40479/1000000 : ℝ) : ℂ) * (sosH7 u v * sosHB7 x y)
    + ((16717/1000000 : ℝ) : ℂ) * (sosH8 u v * sosHB8 x y)
    + ((99/6250 : ℝ) : ℂ) * (sosH9 u v * sosHB9 x y)
    + ((1857/100000 : ℝ) : ℂ) * (sosH10 u v * sosHB10 x y)
    + ((7633/1000000 : ℝ) : ℂ) * (sosH11 u v * sosHB11 x y)
    + ((187/25000 : ℝ) : ℂ) * (sosH12 u v * sosHB12 x y)
    + ((3591/500000 : ℝ) : ℂ) * (sosH13 u v * sosHB13 x y)
    + ((2941/500000 : ℝ) : ℂ) * (sosH14 u v * sosHB14 x y)
    + ((1543/500000 : ℝ) : ℂ) * (sosH15 u v * sosHB15 x y)

theorem term_re_nonneg (w : ℝ) (hw : 0 ≤ w) (h : ℂ) : 0 ≤ ((w : ℂ) * (h * conj h)).re := by
  rw [mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg hw (Complex.normSq_nonneg h)

theorem sosSum_re_nonneg (u v : ℂ) : 0 ≤ (sosSum u v (conj u) (conj v)).re := by
  simp only [sosSum, sosHB0_conj, sosHB1_conj, sosHB2_conj, sosHB3_conj, sosHB4_conj, sosHB5_conj, sosHB6_conj, sosHB7_conj, sosHB8_conj, sosHB9_conj, sosHB10_conj, sosHB11_conj, sosHB12_conj, sosHB13_conj, sosHB14_conj, sosHB15_conj, Complex.add_re]
  have t0 := term_re_nonneg (18297/100000) (by norm_num) (sosH0 u v)
  have t1 := term_re_nonneg (18531/25000) (by norm_num) (sosH1 u v)
  have t2 := term_re_nonneg (884591/500000) (by norm_num) (sosH2 u v)
  have t3 := term_re_nonneg (1042413/1000000) (by norm_num) (sosH3 u v)
  have t4 := term_re_nonneg (33631/250000) (by norm_num) (sosH4 u v)
  have t5 := term_re_nonneg (497453/1000000) (by norm_num) (sosH5 u v)
  have t6 := term_re_nonneg (224519/500000) (by norm_num) (sosH6 u v)
  have t7 := term_re_nonneg (40479/1000000) (by norm_num) (sosH7 u v)
  have t8 := term_re_nonneg (16717/1000000) (by norm_num) (sosH8 u v)
  have t9 := term_re_nonneg (99/6250) (by norm_num) (sosH9 u v)
  have t10 := term_re_nonneg (1857/100000) (by norm_num) (sosH10 u v)
  have t11 := term_re_nonneg (7633/1000000) (by norm_num) (sosH11 u v)
  have t12 := term_re_nonneg (187/25000) (by norm_num) (sosH12 u v)
  have t13 := term_re_nonneg (3591/500000) (by norm_num) (sosH13 u v)
  have t14 := term_re_nonneg (2941/500000) (by norm_num) (sosH14 u v)
  have t15 := term_re_nonneg (1543/500000) (by norm_num) (sosH15 u v)
  linarith

/-- The polynomial remainder `remPoly`, in independent variables `(u, v, x, y)`. -/
def remPoly (u v x y : ℂ) : ℂ :=
  (1265228076739/100000000000000 : ℂ)
    + ((-3217978039/100000000000000 : ℂ) - 267750223/12500000000000 * I) * (v) + ((-3217978039/100000000000000 : ℂ) + 267750223/12500000000000 * I) * (y)
    + ((-11592918899/100000000000000 : ℂ) - 920010461/6250000000000 * I) * (v ^ 2) + ((-11592918899/100000000000000 : ℂ) + 920010461/6250000000000 * I) * (y ^ 2)
    + ((4373239551/100000000000000 : ℂ) + 616393757/6250000000000 * I) * (v ^ 3) + ((4373239551/100000000000000 : ℂ) - 616393757/6250000000000 * I) * (y ^ 3)
    + ((80696741/3125000000000 : ℂ) - 1189071941/12500000000000 * I) * (u * y ^ 3) + ((80696741/3125000000000 : ℂ) + 1189071941/12500000000000 * I) * (x * v ^ 3)
    + ((-12513472279/100000000000000 : ℂ) + 20311080709/100000000000000 * I) * (u * y ^ 2) + ((-12513472279/100000000000000 : ℂ) - 20311080709/100000000000000 * I) * (x * v ^ 2)
    + ((7571320689/50000000000000 : ℂ) + 12445108473/50000000000000 * I) * (u * y) + ((7571320689/50000000000000 : ℂ) - 12445108473/50000000000000 * I) * (x * v)
    + ((-6958412963/100000000000000 : ℂ) - 6891672821/50000000000000 * I) * (u) + ((-6958412963/100000000000000 : ℂ) + 6891672821/50000000000000 * I) * (x)
    + ((2900694903/50000000000000 : ℂ) - 9847679767/100000000000000 * I) * (u * v) + ((2900694903/50000000000000 : ℂ) + 9847679767/100000000000000 * I) * (x * y)
    + ((519450087/25000000000000 : ℂ) - 59221629/4000000000000 * I) * (u * v ^ 2) + ((519450087/25000000000000 : ℂ) + 59221629/4000000000000 * I) * (x * y ^ 2)
    + ((-3911203639/100000000000000 : ℂ) + 7155224199/100000000000000 * I) * (u * v ^ 3) + ((-3911203639/100000000000000 : ℂ) - 7155224199/100000000000000 * I) * (x * y ^ 3)
    + ((288591259/100000000000000 : ℂ) + 3335971561/50000000000000 * I) * (u ^ 2 * y ^ 3) + ((288591259/100000000000000 : ℂ) - 3335971561/50000000000000 * I) * (x ^ 2 * v ^ 3)
    + ((390619483/12500000000000 : ℂ) + 234776713/20000000000000 * I) * (u ^ 2 * y ^ 2) + ((390619483/12500000000000 : ℂ) - 234776713/20000000000000 * I) * (x ^ 2 * v ^ 2)
    + ((2579435581/12500000000000 : ℂ) + 4321469797/50000000000000 * I) * (u ^ 2 * y) + ((2579435581/12500000000000 : ℂ) - 4321469797/50000000000000 * I) * (x ^ 2 * v)
    + ((444224393/20000000000000 : ℂ) - 2719801279/25000000000000 * I) * (u ^ 2) + ((444224393/20000000000000 : ℂ) + 2719801279/25000000000000 * I) * (x ^ 2)
    + ((-2084128091/10000000000000 : ℂ) + 9388373339/100000000000000 * I) * (u ^ 2 * v) + ((-2084128091/10000000000000 : ℂ) - 9388373339/100000000000000 * I) * (x ^ 2 * y)
    + ((1682923797/50000000000000 : ℂ) - 3918913847/100000000000000 * I) * (u ^ 2 * v ^ 2) + ((1682923797/50000000000000 : ℂ) + 3918913847/100000000000000 * I) * (x ^ 2 * y ^ 2)
    + ((25876633/2000000000000 : ℂ) + 3689465459/100000000000000 * I) * (u ^ 2 * v ^ 3) + ((25876633/2000000000000 : ℂ) - 3689465459/100000000000000 * I) * (x ^ 2 * y ^ 3)
    + ((27416307/1000000000000 : ℂ) + 118299/15625000000 * I) * (u ^ 3 * y ^ 3) + ((27416307/1000000000000 : ℂ) - 118299/15625000000 * I) * (x ^ 3 * v ^ 3)
    + ((20597791/5000000000000 : ℂ) - 68838691/2500000000000 * I) * (u ^ 3 * y ^ 2) + ((20597791/5000000000000 : ℂ) + 68838691/2500000000000 * I) * (x ^ 3 * v ^ 2)
    + ((-330165393/5000000000000 : ℂ) - 14982903/2000000000000 * I) * (u ^ 3 * y) + ((-330165393/5000000000000 : ℂ) + 14982903/2000000000000 * I) * (x ^ 3 * v)
    + ((77327317/2500000000000 : ℂ) - 116821197/1250000000000 * I) * (u ^ 3) + ((77327317/2500000000000 : ℂ) + 116821197/1250000000000 * I) * (x ^ 3)
    + ((45459/5000000000 : ℂ) + 274111/5000000000 * I) * (u ^ 3 * v) + ((45459/5000000000 : ℂ) - 274111/5000000000 * I) * (x ^ 3 * y)

/-- `(a + b i) m + (a - b i) m̄ = 2 Re((a + b i) m)`. -/
def pairTerm (a b : ℝ) (m : ℂ) : ℂ := ((a : ℂ) + b * I) * m + ((a : ℂ) - b * I) * conj m

theorem pairTerm_re_ge (a b : ℝ) (m : ℂ) (hm : ‖m‖ ≤ 1) :
    -(2 * (|a| + |b|)) ≤ (pairTerm a b m).re := by
  have h1 : |m.re| ≤ 1 := (abs_re_le_norm m).trans hm
  have h2 : |m.im| ≤ 1 := (abs_im_le_norm m).trans hm
  have e : (pairTerm a b m).re = 2 * (a * m.re - b * m.im) := by
    simp [pairTerm, Complex.mul_re, Complex.mul_im]; ring
  rw [e]
  have h3 : |a * m.re| ≤ |a| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h1
  have h4 : |b * m.im| ≤ |b| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h2
  have := neg_abs_le (a * m.re)
  have := le_abs_self (b * m.im)
  linarith

/-- The monomials `u^a v^b` (negative exponents via `conj`) occurring in `remPoly`. -/
def remMonos (u v : ℂ) : Fin 22 → ℂ := ![v, v ^ 2, v ^ 3, u * conj v ^ 3, u * conj v ^ 2, u * conj v, u, u * v, u * v ^ 2, u * v ^ 3, u ^ 2 * conj v ^ 3, u ^ 2 * conj v ^ 2, u ^ 2 * conj v, u ^ 2, u ^ 2 * v, u ^ 2 * v ^ 2, u ^ 2 * v ^ 3, u ^ 3 * conj v ^ 3, u ^ 3 * conj v ^ 2, u ^ 3 * conj v, u ^ 3, u ^ 3 * v]

/-- `remPoly` written through `pairTerm`. -/
def remCore (m : Fin 22 → ℂ) : ℂ :=
  ((1265228076739/100000000000000 : ℝ) : ℂ)
    + pairTerm (-3217978039/100000000000000) (-267750223/12500000000000) (m 0)
    + pairTerm (-11592918899/100000000000000) (-920010461/6250000000000) (m 1)
    + pairTerm (4373239551/100000000000000) (616393757/6250000000000) (m 2)
    + pairTerm (80696741/3125000000000) (-1189071941/12500000000000) (m 3)
    + pairTerm (-12513472279/100000000000000) (20311080709/100000000000000) (m 4)
    + pairTerm (7571320689/50000000000000) (12445108473/50000000000000) (m 5)
    + pairTerm (-6958412963/100000000000000) (-6891672821/50000000000000) (m 6)
    + pairTerm (2900694903/50000000000000) (-9847679767/100000000000000) (m 7)
    + pairTerm (519450087/25000000000000) (-59221629/4000000000000) (m 8)
    + pairTerm (-3911203639/100000000000000) (7155224199/100000000000000) (m 9)
    + pairTerm (288591259/100000000000000) (3335971561/50000000000000) (m 10)
    + pairTerm (390619483/12500000000000) (234776713/20000000000000) (m 11)
    + pairTerm (2579435581/12500000000000) (4321469797/50000000000000) (m 12)
    + pairTerm (444224393/20000000000000) (-2719801279/25000000000000) (m 13)
    + pairTerm (-2084128091/10000000000000) (9388373339/100000000000000) (m 14)
    + pairTerm (1682923797/50000000000000) (-3918913847/100000000000000) (m 15)
    + pairTerm (25876633/2000000000000) (3689465459/100000000000000) (m 16)
    + pairTerm (27416307/1000000000000) (118299/15625000000) (m 17)
    + pairTerm (20597791/5000000000000) (-68838691/2500000000000) (m 18)
    + pairTerm (-330165393/5000000000000) (-14982903/2000000000000) (m 19)
    + pairTerm (77327317/2500000000000) (-116821197/1250000000000) (m 20)
    + pairTerm (45459/5000000000) (274111/5000000000) (m 21)

theorem remPoly_eq (u v : ℂ) : remPoly u v (conj u) (conj v) = remCore (remMonos u v) := by
  simp only [remPoly, remCore, remMonos, pairTerm, Matrix.cons_val, map_mul, map_pow, conj_conj]
  push_cast
  ring

theorem remMonos_norm_le (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (k : Fin 22) :
    ‖remMonos u v k‖ ≤ 1 := by
  fin_cases k <;> simp [remMonos, norm_mul, norm_pow, Complex.norm_conj, hu, hv]

theorem remCore_re_nonneg (m : Fin 22 → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1) : 0 ≤ (remCore m).re := by
  have h0 := pairTerm_re_ge (-3217978039/100000000000000) (-267750223/12500000000000) (m 0) (hm 0)
  rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)] at h0
  have h1 := pairTerm_re_ge (-11592918899/100000000000000) (-920010461/6250000000000) (m 1) (hm 1)
  rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)] at h1
  have h2 := pairTerm_re_ge (4373239551/100000000000000) (616393757/6250000000000) (m 2) (hm 2)
  rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)] at h2
  have h3 := pairTerm_re_ge (80696741/3125000000000) (-1189071941/12500000000000) (m 3) (hm 3)
  rw [abs_of_pos (by norm_num), abs_of_neg (by norm_num)] at h3
  have h4 := pairTerm_re_ge (-12513472279/100000000000000) (20311080709/100000000000000) (m 4) (hm 4)
  rw [abs_of_neg (by norm_num), abs_of_pos (by norm_num)] at h4
  have h5 := pairTerm_re_ge (7571320689/50000000000000) (12445108473/50000000000000) (m 5) (hm 5)
  rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)] at h5
  have h6 := pairTerm_re_ge (-6958412963/100000000000000) (-6891672821/50000000000000) (m 6) (hm 6)
  rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)] at h6
  have h7 := pairTerm_re_ge (2900694903/50000000000000) (-9847679767/100000000000000) (m 7) (hm 7)
  rw [abs_of_pos (by norm_num), abs_of_neg (by norm_num)] at h7
  have h8 := pairTerm_re_ge (519450087/25000000000000) (-59221629/4000000000000) (m 8) (hm 8)
  rw [abs_of_pos (by norm_num), abs_of_neg (by norm_num)] at h8
  have h9 := pairTerm_re_ge (-3911203639/100000000000000) (7155224199/100000000000000) (m 9) (hm 9)
  rw [abs_of_neg (by norm_num), abs_of_pos (by norm_num)] at h9
  have h10 := pairTerm_re_ge (288591259/100000000000000) (3335971561/50000000000000) (m 10) (hm 10)
  rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)] at h10
  have h11 := pairTerm_re_ge (390619483/12500000000000) (234776713/20000000000000) (m 11) (hm 11)
  rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)] at h11
  have h12 := pairTerm_re_ge (2579435581/12500000000000) (4321469797/50000000000000) (m 12) (hm 12)
  rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)] at h12
  have h13 := pairTerm_re_ge (444224393/20000000000000) (-2719801279/25000000000000) (m 13) (hm 13)
  rw [abs_of_pos (by norm_num), abs_of_neg (by norm_num)] at h13
  have h14 := pairTerm_re_ge (-2084128091/10000000000000) (9388373339/100000000000000) (m 14) (hm 14)
  rw [abs_of_neg (by norm_num), abs_of_pos (by norm_num)] at h14
  have h15 := pairTerm_re_ge (1682923797/50000000000000) (-3918913847/100000000000000) (m 15) (hm 15)
  rw [abs_of_pos (by norm_num), abs_of_neg (by norm_num)] at h15
  have h16 := pairTerm_re_ge (25876633/2000000000000) (3689465459/100000000000000) (m 16) (hm 16)
  rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)] at h16
  have h17 := pairTerm_re_ge (27416307/1000000000000) (118299/15625000000) (m 17) (hm 17)
  rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)] at h17
  have h18 := pairTerm_re_ge (20597791/5000000000000) (-68838691/2500000000000) (m 18) (hm 18)
  rw [abs_of_pos (by norm_num), abs_of_neg (by norm_num)] at h18
  have h19 := pairTerm_re_ge (-330165393/5000000000000) (-14982903/2000000000000) (m 19) (hm 19)
  rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)] at h19
  have h20 := pairTerm_re_ge (77327317/2500000000000) (-116821197/1250000000000) (m 20) (hm 20)
  rw [abs_of_pos (by norm_num), abs_of_neg (by norm_num)] at h20
  have h21 := pairTerm_re_ge (45459/5000000000) (274111/5000000000) (m 21) (hm 21)
  rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)] at h21
  simp only [remCore, Complex.add_re, Complex.ofReal_re]
  linarith

/-- The certificate identity, valid whenever `u x = v y = 1`. -/
theorem key_identity (u v x y : ℂ) (hu : u * x = 1) (hv : v * y = 1) :
    (((67 / 10 : ℝ) ^ 2 : ℝ) : ℂ) - cubicPoly u v 1 * cubicBar x y
      = sosSum u v x y + remPoly u v x y := by
  simp only [sosSum, sosH0, sosHB0, sosH1, sosHB1, sosH2, sosHB2, sosH3, sosHB3, sosH4, sosHB4, sosH5, sosHB5, sosH6, sosHB6, sosH7, sosHB7, sosH8, sosHB8, sosH9, sosHB9, sosH10, sosHB10, sosH11, sosHB11, sosH12, sosHB12, sosH13, sosHB13, sosH14, sosHB14, sosH15, sosHB15, cubicPoly, cubicBar, remPoly]
  push_cast
  linear_combination
    ((9388348749323/100000000000000 : ℂ) * u ^ 2 * v ^ 3 * x ^ 2 * y ^ 3 * I ^ 2 -
      (4453061097931/50000000000000 : ℂ) * u ^ 2 * v ^ 3 * x ^ 2 * y ^ 3 +
      (1291497348379/10000000000000 : ℂ) * u ^ 2 * v ^ 3 * x ^ 2 * y ^ 2 * I ^ 2 -
      (1184838590453/20000000000000 : ℂ) * u ^ 2 * v ^ 3 * x ^ 2 * y ^ 2 * I -
      (1964504723397/25000000000000 : ℂ) * u ^ 2 * v ^ 3 * x ^ 2 * y ^ 2 -
      (222655861299/2500000000000 : ℂ) * u ^ 2 * v ^ 3 * x ^ 2 * y * I ^ 2 +
      (4925480945829/100000000000000 : ℂ) * u ^ 2 * v ^ 3 * x ^ 2 * y * I +
      (523535381139/100000000000000 : ℂ) * u ^ 2 * v ^ 3 * x ^ 2 * y +
      (499592281007/12500000000000 : ℂ) * u ^ 2 * v ^ 3 * x ^ 2 * I ^ 2 -
      (9399808716961/50000000000000 : ℂ) * u ^ 2 * v ^ 3 * x ^ 2 * I +
      (1719336209787/50000000000000 : ℂ) * u ^ 2 * v ^ 3 * x ^ 2 - (6819179074797/50000000000000
      : ℂ) * u ^ 2 * v ^ 3 * x * y ^ 3 * I ^ 2 + (15519414089911/100000000000000 : ℂ) * u ^ 2 *
      v ^ 3 * x * y ^ 3 * I + (1661889554733/100000000000000 : ℂ) * u ^ 2 * v ^ 3 * x * y ^ 3 -
      (2689354945843/50000000000000 : ℂ) * u ^ 2 * v ^ 3 * x * y ^ 2 * I ^ 2 +
      (3451245520487/50000000000000 : ℂ) * u ^ 2 * v ^ 3 * x * y ^ 2 * I -
      (354231757009/20000000000000 : ℂ) * u ^ 2 * v ^ 3 * x * y ^ 2 +
      (497268878577/6250000000000 : ℂ) * u ^ 2 * v ^ 3 * x * y * I ^ 2 -
      (416021933689/4000000000000 : ℂ) * u ^ 2 * v ^ 3 * x * y * I +
      (809125569413/25000000000000 : ℂ) * u ^ 2 * v ^ 3 * x * y + (4932178239769/50000000000000
      : ℂ) * u ^ 2 * v ^ 3 * x * I ^ 2 - (2099583322459/12500000000000 : ℂ) * u ^ 2 * v ^ 3 * x
      * I + (115804458777/2000000000000 : ℂ) * u ^ 2 * v ^ 3 * x - (338490266307/10000000000000
      : ℂ) * u ^ 2 * v ^ 3 * y ^ 3 * I ^ 2 + (10444169960093/100000000000000 : ℂ) * u ^ 2 * v ^
      3 * y ^ 3 * I - (506545281469/12500000000000 : ℂ) * u ^ 2 * v ^ 3 * y ^ 3 -
      (87794596713/3125000000000 : ℂ) * u ^ 2 * v ^ 3 * y ^ 2 * I ^ 2 +
      (5006702956521/50000000000000 : ℂ) * u ^ 2 * v ^ 3 * y ^ 2 * I -
      (7218624381049/100000000000000 : ℂ) * u ^ 2 * v ^ 3 * y ^ 2 +
      (2734025542439/100000000000000 : ℂ) * u ^ 2 * v ^ 3 * y * I ^ 2 +
      (7081867231583/50000000000000 : ℂ) * u ^ 2 * v ^ 3 * y * I - (677420226631/12500000000000
      : ℂ) * u ^ 2 * v ^ 3 * y - (517753519477/50000000000000 : ℂ) * u ^ 2 * v ^ 3 * I ^ 2 +
      (3689465459/100000000000000 : ℂ) * u ^ 2 * v ^ 3 * I - (129276650913/12500000000000 : ℂ) *
      u ^ 2 * v ^ 3 + (1291497348379/10000000000000 : ℂ) * u ^ 2 * v ^ 2 * x ^ 2 * y ^ 3 * I ^ 2
      + (1184838590453/20000000000000 : ℂ) * u ^ 2 * v ^ 2 * x ^ 2 * y ^ 3 * I -
      (1964504723397/25000000000000 : ℂ) * u ^ 2 * v ^ 2 * x ^ 2 * y ^ 3 +
      (64935450041291/100000000000000 : ℂ) * u ^ 2 * v ^ 2 * x ^ 2 * y ^ 2 * I ^ 2 -
      (34694249993109/100000000000000 : ℂ) * u ^ 2 * v ^ 2 * x ^ 2 * y ^ 2 +
      (9579830419501/100000000000000 : ℂ) * u ^ 2 * v ^ 2 * x ^ 2 * y * I ^ 2 -
      (1545824492379/50000000000000 : ℂ) * u ^ 2 * v ^ 2 * x ^ 2 * y * I +
      (17814156926081/100000000000000 : ℂ) * u ^ 2 * v ^ 2 * x ^ 2 * y +
      (17760357247859/100000000000000 : ℂ) * u ^ 2 * v ^ 2 * x ^ 2 * I ^ 2 -
      (10821627201119/20000000000000 : ℂ) * u ^ 2 * v ^ 2 * x ^ 2 * I -
      (490881250119/50000000000000 : ℂ) * u ^ 2 * v ^ 2 * x ^ 2 + (7679682889431/100000000000000
      : ℂ) * u ^ 2 * v ^ 2 * x * y ^ 3 * I ^ 2 + (1854928698949/20000000000000 : ℂ) * u ^ 2 * v
      ^ 2 * x * y ^ 3 * I + (5509413577847/100000000000000 : ℂ) * u ^ 2 * v ^ 2 * x * y ^ 3 -
      (13013267975497/50000000000000 : ℂ) * u ^ 2 * v ^ 2 * x * y ^ 2 * I ^ 2 -
      (730137296281/50000000000000 : ℂ) * u ^ 2 * v ^ 2 * x * y ^ 2 * I -
      (265707681841/10000000000000 : ℂ) * u ^ 2 * v ^ 2 * x * y ^ 2 -
      (3932353290303/100000000000000 : ℂ) * u ^ 2 * v ^ 2 * x * y * I ^ 2 +
      (3062098174383/20000000000000 : ℂ) * u ^ 2 * v ^ 2 * x * y * I -
      (8315469648617/100000000000000 : ℂ) * u ^ 2 * v ^ 2 * x * y +
      (29014305983023/100000000000000 : ℂ) * u ^ 2 * v ^ 2 * x * I ^ 2 -
      (8491821523571/12500000000000 : ℂ) * u ^ 2 * v ^ 2 * x * I +
      (15215882961807/100000000000000 : ℂ) * u ^ 2 * v ^ 2 * x - (3591881070769/10000000000000 :
      ℂ) * u ^ 2 * v ^ 2 * y ^ 3 * I ^ 2 + (93239574754739/100000000000000 : ℂ) * u ^ 2 * v ^ 2
      * y ^ 3 * I - (2915477416237/20000000000000 : ℂ) * u ^ 2 * v ^ 2 * y ^ 3 -
      (37801692139/781250000000 : ℂ) * u ^ 2 * v ^ 2 * y ^ 2 * I ^ 2 +
      (10398680485741/20000000000000 : ℂ) * u ^ 2 * v ^ 2 * y ^ 2 * I -
      (2710616688841/50000000000000 : ℂ) * u ^ 2 * v ^ 2 * y ^ 2 +
      (9956300913069/100000000000000 : ℂ) * u ^ 2 * v ^ 2 * y * I ^ 2 +
      (17772359915079/100000000000000 : ℂ) * u ^ 2 * v ^ 2 * y * I +
      (11459431683499/50000000000000 : ℂ) * u ^ 2 * v ^ 2 * y - (497165302891/50000000000000 :
      ℂ) * u ^ 2 * v ^ 2 * I ^ 2 - (14164434977013/100000000000000 : ℂ) * u ^ 2 * v ^ 2 * I +
      (7161925797299/100000000000000 : ℂ) * u ^ 2 * v ^ 2 - (222655861299/2500000000000 : ℂ) * u
      ^ 2 * v * x ^ 2 * y ^ 3 * I ^ 2 - (4925480945829/100000000000000 : ℂ) * u ^ 2 * v * x ^ 2
      * y ^ 3 * I + (523535381139/100000000000000 : ℂ) * u ^ 2 * v * x ^ 2 * y ^ 3 +
      (9579830419501/100000000000000 : ℂ) * u ^ 2 * v * x ^ 2 * y ^ 2 * I ^ 2 +
      (1545824492379/50000000000000 : ℂ) * u ^ 2 * v * x ^ 2 * y ^ 2 * I +
      (17814156926081/100000000000000 : ℂ) * u ^ 2 * v * x ^ 2 * y ^ 2 +
      (33518786511681/25000000000000 : ℂ) * u ^ 2 * v * x ^ 2 * y * I ^ 2 -
      (9937772794349/20000000000000 : ℂ) * u ^ 2 * v * x ^ 2 * y - (305260588019/10000000000000
      : ℂ) * u ^ 2 * v * x ^ 2 * I ^ 2 + (13529532396371/25000000000000 : ℂ) * u ^ 2 * v * x ^ 2
      * I - (10762233860737/100000000000000 : ℂ) * u ^ 2 * v * x ^ 2 +
      (76722740531021/100000000000000 : ℂ) * u ^ 2 * v * x * y ^ 3 * I ^ 2 -
      (5570425041351/20000000000000 : ℂ) * u ^ 2 * v * x * y ^ 3 * I -
      (15745282914279/100000000000000 : ℂ) * u ^ 2 * v * x * y ^ 3 +
      (25356737646541/100000000000000 : ℂ) * u ^ 2 * v * x * y ^ 2 * I ^ 2 -
      (22726839159247/100000000000000 : ℂ) * u ^ 2 * v * x * y ^ 2 * I -
      (6856904438127/50000000000000 : ℂ) * u ^ 2 * v * x * y ^ 2 -
      (39294289928803/100000000000000 : ℂ) * u ^ 2 * v * x * y * I ^ 2 +
      (1773579757419/5000000000000 : ℂ) * u ^ 2 * v * x * y * I + (1349801256749/6250000000000 :
      ℂ) * u ^ 2 * v * x * y - (32894246469791/50000000000000 : ℂ) * u ^ 2 * v * x * I ^ 2 +
      (107123729246177/100000000000000 : ℂ) * u ^ 2 * v * x * I - (3939208766031/100000000000000
      : ℂ) * u ^ 2 * v * x + (1634576630973/6250000000000 : ℂ) * u ^ 2 * v * y ^ 3 * I ^ 2 -
      (16664622404813/50000000000000 : ℂ) * u ^ 2 * v * y ^ 3 * I + (378430809373/1250000000000
      : ℂ) * u ^ 2 * v * y ^ 3 + (519883823929/12500000000000 : ℂ) * u ^ 2 * v * y ^ 2 * I ^ 2 +
      (19270248606517/50000000000000 : ℂ) * u ^ 2 * v * y ^ 2 * I +
      (41028630044797/100000000000000 : ℂ) * u ^ 2 * v * y ^ 2 - (1539537700531/5000000000000 :
      ℂ) * u ^ 2 * v * y * I ^ 2 + (10962138399303/25000000000000 : ℂ) * u ^ 2 * v * y * I -
      (41651919847/1562500000000 : ℂ) * u ^ 2 * v * y - (760313979001/12500000000000 : ℂ) * u ^
      2 * v * I ^ 2 + (34107370533249/50000000000000 : ℂ) * u ^ 2 * v * I -
      (10325298012867/50000000000000 : ℂ) * u ^ 2 * v + (499592281007/12500000000000 : ℂ) * u ^
      2 * x ^ 2 * y ^ 3 * I ^ 2 + (9399808716961/50000000000000 : ℂ) * u ^ 2 * x ^ 2 * y ^ 3 * I
      + (1719336209787/50000000000000 : ℂ) * u ^ 2 * x ^ 2 * y ^ 3 +
      (17760357247859/100000000000000 : ℂ) * u ^ 2 * x ^ 2 * y ^ 2 * I ^ 2 +
      (10821627201119/20000000000000 : ℂ) * u ^ 2 * x ^ 2 * y ^ 2 * I -
      (490881250119/50000000000000 : ℂ) * u ^ 2 * x ^ 2 * y ^ 2 - (305260588019/10000000000000 :
      ℂ) * u ^ 2 * x ^ 2 * y * I ^ 2 - (13529532396371/25000000000000 : ℂ) * u ^ 2 * x ^ 2 * y *
      I - (10762233860737/100000000000000 : ℂ) * u ^ 2 * x ^ 2 * y +
      (15391387500871/12500000000000 : ℂ) * u ^ 2 * x ^ 2 * I ^ 2 -
      (25855916711561/20000000000000 : ℂ) * u ^ 2 * x ^ 2 - (47724670282749/100000000000000 : ℂ)
      * u ^ 2 * x * y ^ 3 * I ^ 2 - (38503578241223/100000000000000 : ℂ) * u ^ 2 * x * y ^ 3 * I
      + (2083277943/125000000000 : ℂ) * u ^ 2 * x * y ^ 3 + (19296484104633/100000000000000 : ℂ)
      * u ^ 2 * x * y ^ 2 * I ^ 2 + (15911028825619/100000000000000 : ℂ) * u ^ 2 * x * y ^ 2 * I
      - (22468167354673/100000000000000 : ℂ) * u ^ 2 * x * y ^ 2 -
      (1584341868147/100000000000000 : ℂ) * u ^ 2 * x * y * I ^ 2 +
      (201951453640427/100000000000000 : ℂ) * u ^ 2 * x * y * I -
      (12947666597851/100000000000000 : ℂ) * u ^ 2 * x * y + (50635581837261/100000000000000 :
      ℂ) * u ^ 2 * x * I ^ 2 + (60065805645893/50000000000000 : ℂ) * u ^ 2 * x * I -
      (41071083697133/25000000000000 : ℂ) * u ^ 2 * x - (9073055749703/10000000000000 : ℂ) * u ^
      2 * y ^ 3 * I ^ 2 + (21502311671501/50000000000000 : ℂ) * u ^ 2 * y ^ 3 * I -
      (4730641965091/100000000000000 : ℂ) * u ^ 2 * y ^ 3 - (12839035322937/50000000000000 : ℂ)
      * u ^ 2 * y ^ 2 * I ^ 2 - (136951935523789/100000000000000 : ℂ) * u ^ 2 * y ^ 2 * I +
      (10612153585797/25000000000000 : ℂ) * u ^ 2 * y ^ 2 + (5532065182579/50000000000000 : ℂ) *
      u ^ 2 * y * I ^ 2 + (28181372030611/100000000000000 : ℂ) * u ^ 2 * y * I +
      (22509846082233/50000000000000 : ℂ) * u ^ 2 * y + (3375114724181/12500000000000 : ℂ) * u ^
      2 * I ^ 2 - (64666349057873/50000000000000 : ℂ) * u ^ 2 * I -
      (183477005597627/100000000000000 : ℂ) * u ^ 2 - (6819179074797/50000000000000 : ℂ) * u * v
      ^ 3 * x ^ 2 * y ^ 3 * I ^ 2 - (15519414089911/100000000000000 : ℂ) * u * v ^ 3 * x ^ 2 * y
      ^ 3 * I + (1661889554733/100000000000000 : ℂ) * u * v ^ 3 * x ^ 2 * y ^ 3 +
      (7679682889431/100000000000000 : ℂ) * u * v ^ 3 * x ^ 2 * y ^ 2 * I ^ 2 -
      (1854928698949/20000000000000 : ℂ) * u * v ^ 3 * x ^ 2 * y ^ 2 * I +
      (5509413577847/100000000000000 : ℂ) * u * v ^ 3 * x ^ 2 * y ^ 2 +
      (76722740531021/100000000000000 : ℂ) * u * v ^ 3 * x ^ 2 * y * I ^ 2 +
      (5570425041351/20000000000000 : ℂ) * u * v ^ 3 * x ^ 2 * y * I -
      (15745282914279/100000000000000 : ℂ) * u * v ^ 3 * x ^ 2 * y -
      (47724670282749/100000000000000 : ℂ) * u * v ^ 3 * x ^ 2 * I ^ 2 +
      (38503578241223/100000000000000 : ℂ) * u * v ^ 3 * x ^ 2 * I + (2083277943/125000000000 :
      ℂ) * u * v ^ 3 * x ^ 2 + (46344109068239/50000000000000 : ℂ) * u * v ^ 3 * x * y ^ 3 * I ^
      2 - (3266107967907/12500000000000 : ℂ) * u * v ^ 3 * x * y ^ 3 +
      (200740011259/1250000000000 : ℂ) * u * v ^ 3 * x * y ^ 2 * I ^ 2 -
      (6827650970457/25000000000000 : ℂ) * u * v ^ 3 * x * y ^ 2 * I -
      (3833298813867/25000000000000 : ℂ) * u * v ^ 3 * x * y ^ 2 -
      (30914788772867/100000000000000 : ℂ) * u * v ^ 3 * x * y * I ^ 2 +
      (29688212793491/100000000000000 : ℂ) * u * v ^ 3 * x * y * I + (75826236063/312500000000 :
      ℂ) * u * v ^ 3 * x * y - (39710788675467/100000000000000 : ℂ) * u * v ^ 3 * x * I ^ 2 +
      (3838415179/50000000000000 : ℂ) * u * v ^ 3 * x * I + (10295675045583/100000000000000 : ℂ)
      * u * v ^ 3 * x + (317162857803/2000000000000 : ℂ) * u * v ^ 3 * y ^ 3 * I ^ 2 +
      (682948785683/10000000000000 : ℂ) * u * v ^ 3 * y ^ 3 * I + (14808496594433/50000000000000
      : ℂ) * u * v ^ 3 * y ^ 3 + (3826908653059/50000000000000 : ℂ) * u * v ^ 3 * y ^ 2 * I ^ 2
      + (11551867878787/100000000000000 : ℂ) * u * v ^ 3 * y ^ 2 * I +
      (27304385236093/100000000000000 : ℂ) * u * v ^ 3 * y ^ 2 - (8521851282027/100000000000000
      : ℂ) * u * v ^ 3 * y * I ^ 2 - (14032792159629/50000000000000 : ℂ) * u * v ^ 3 * y * I -
      (360706255563/50000000000000 : ℂ) * u * v ^ 3 * y + (237165039063/5000000000000 : ℂ) * u *
      v ^ 3 * I ^ 2 + (16807460624199/100000000000000 : ℂ) * u * v ^ 3 * I +
      (8814131477621/100000000000000 : ℂ) * u * v ^ 3 - (2689354945843/50000000000000 : ℂ) * u *
      v ^ 2 * x ^ 2 * y ^ 3 * I ^ 2 - (3451245520487/50000000000000 : ℂ) * u * v ^ 2 * x ^ 2 * y
      ^ 3 * I - (354231757009/20000000000000 : ℂ) * u * v ^ 2 * x ^ 2 * y ^ 3 -
      (13013267975497/50000000000000 : ℂ) * u * v ^ 2 * x ^ 2 * y ^ 2 * I ^ 2 +
      (730137296281/50000000000000 : ℂ) * u * v ^ 2 * x ^ 2 * y ^ 2 * I -
      (265707681841/10000000000000 : ℂ) * u * v ^ 2 * x ^ 2 * y ^ 2 +
      (25356737646541/100000000000000 : ℂ) * u * v ^ 2 * x ^ 2 * y * I ^ 2 +
      (22726839159247/100000000000000 : ℂ) * u * v ^ 2 * x ^ 2 * y * I -
      (6856904438127/50000000000000 : ℂ) * u * v ^ 2 * x ^ 2 * y +
      (19296484104633/100000000000000 : ℂ) * u * v ^ 2 * x ^ 2 * I ^ 2 -
      (15911028825619/100000000000000 : ℂ) * u * v ^ 2 * x ^ 2 * I -
      (22468167354673/100000000000000 : ℂ) * u * v ^ 2 * x ^ 2 + (200740011259/1250000000000 :
      ℂ) * u * v ^ 2 * x * y ^ 3 * I ^ 2 + (6827650970457/25000000000000 : ℂ) * u * v ^ 2 * x *
      y ^ 3 * I - (3833298813867/25000000000000 : ℂ) * u * v ^ 2 * x * y ^ 3 +
      (35077405252913/25000000000000 : ℂ) * u * v ^ 2 * x * y ^ 2 * I ^ 2 -
      (15039165491779/20000000000000 : ℂ) * u * v ^ 2 * x * y ^ 2 +
      (28085579681139/100000000000000 : ℂ) * u * v ^ 2 * x * y * I ^ 2 -
      (36739379496913/100000000000000 : ℂ) * u * v ^ 2 * x * y * I +
      (1460289066879/25000000000000 : ℂ) * u * v ^ 2 * x * y + (808171484987/100000000000000 :
      ℂ) * u * v ^ 2 * x * I ^ 2 - (99751793667/1250000000000 : ℂ) * u * v ^ 2 * x * I +
      (1464651550011/25000000000000 : ℂ) * u * v ^ 2 * x + (44852308167809/100000000000000 : ℂ)
      * u * v ^ 2 * y ^ 3 * I ^ 2 - (192901847603/1562500000000 : ℂ) * u * v ^ 2 * y ^ 3 * I +
      (2288833190699/50000000000000 : ℂ) * u * v ^ 2 * y ^ 3 - (1216184740677/3125000000000 : ℂ)
      * u * v ^ 2 * y ^ 2 * I ^ 2 + (2127461666753/25000000000000 : ℂ) * u * v ^ 2 * y ^ 2 * I +
      (28689333308717/100000000000000 : ℂ) * u * v ^ 2 * y ^ 2 + (2629418439363/50000000000000 :
      ℂ) * u * v ^ 2 * y * I ^ 2 + (33624171238593/50000000000000 : ℂ) * u * v ^ 2 * y * I +
      (6196677244441/20000000000000 : ℂ) * u * v ^ 2 * y + (31140158744781/100000000000000 : ℂ)
      * u * v ^ 2 * I ^ 2 - (85601206149147/100000000000000 : ℂ) * u * v ^ 2 * I +
      (1866217778433/6250000000000 : ℂ) * u * v ^ 2 + (497268878577/6250000000000 : ℂ) * u * v *
      x ^ 2 * y ^ 3 * I ^ 2 + (416021933689/4000000000000 : ℂ) * u * v * x ^ 2 * y ^ 3 * I +
      (809125569413/25000000000000 : ℂ) * u * v * x ^ 2 * y ^ 3 - (3932353290303/100000000000000
      : ℂ) * u * v * x ^ 2 * y ^ 2 * I ^ 2 - (3062098174383/20000000000000 : ℂ) * u * v * x ^ 2
      * y ^ 2 * I - (8315469648617/100000000000000 : ℂ) * u * v * x ^ 2 * y ^ 2 -
      (39294289928803/100000000000000 : ℂ) * u * v * x ^ 2 * y * I ^ 2 -
      (1773579757419/5000000000000 : ℂ) * u * v * x ^ 2 * y * I + (1349801256749/6250000000000 :
      ℂ) * u * v * x ^ 2 * y - (1584341868147/100000000000000 : ℂ) * u * v * x ^ 2 * I ^ 2 -
      (201951453640427/100000000000000 : ℂ) * u * v * x ^ 2 * I -
      (12947666597851/100000000000000 : ℂ) * u * v * x ^ 2 - (30914788772867/100000000000000 :
      ℂ) * u * v * x * y ^ 3 * I ^ 2 - (29688212793491/100000000000000 : ℂ) * u * v * x * y ^ 3
      * I + (75826236063/312500000000 : ℂ) * u * v * x * y ^ 3 + (28085579681139/100000000000000
      : ℂ) * u * v * x * y ^ 2 * I ^ 2 + (36739379496913/100000000000000 : ℂ) * u * v * x * y ^
      2 * I + (1460289066879/25000000000000 : ℂ) * u * v * x * y ^ 2 +
      (565970760717307/100000000000000 : ℂ) * u * v * x * y * I ^ 2 -
      (59349416274813/50000000000000 : ℂ) * u * v * x * y + (44906953620047/20000000000000 : ℂ)
      * u * v * x * I ^ 2 - (321267576408091/100000000000000 : ℂ) * u * v * x * I +
      (5167572721367/50000000000000 : ℂ) * u * v * x + (76119286348757/100000000000000 : ℂ) * u
      * v * y ^ 3 * I ^ 2 - (1987557231657/12500000000000 : ℂ) * u * v * y ^ 3 * I -
      (16973129801583/25000000000000 : ℂ) * u * v * y ^ 3 - (65531146806159/20000000000000 : ℂ)
      * u * v * y ^ 2 * I ^ 2 - (7945687182333/50000000000000 : ℂ) * u * v * y ^ 2 * I -
      (1631698133859/4000000000000 : ℂ) * u * v * y ^ 2 - (847868074751/2500000000000 : ℂ) * u *
      v * y * I ^ 2 + (45435585315171/100000000000000 : ℂ) * u * v * y * I +
      (35606362932579/50000000000000 : ℂ) * u * v * y - (117112923089933/50000000000000 : ℂ) * u
      * v * I ^ 2 - (20814299435391/10000000000000 : ℂ) * u * v * I +
      (14713014866183/50000000000000 : ℂ) * u * v + (4932178239769/50000000000000 : ℂ) * u * x ^
      2 * y ^ 3 * I ^ 2 + (2099583322459/12500000000000 : ℂ) * u * x ^ 2 * y ^ 3 * I +
      (115804458777/2000000000000 : ℂ) * u * x ^ 2 * y ^ 3 + (29014305983023/100000000000000 :
      ℂ) * u * x ^ 2 * y ^ 2 * I ^ 2 + (8491821523571/12500000000000 : ℂ) * u * x ^ 2 * y ^ 2 *
      I + (15215882961807/100000000000000 : ℂ) * u * x ^ 2 * y ^ 2 -
      (32894246469791/50000000000000 : ℂ) * u * x ^ 2 * y * I ^ 2 -
      (107123729246177/100000000000000 : ℂ) * u * x ^ 2 * y * I - (3939208766031/100000000000000
      : ℂ) * u * x ^ 2 * y + (50635581837261/100000000000000 : ℂ) * u * x ^ 2 * I ^ 2 -
      (60065805645893/50000000000000 : ℂ) * u * x ^ 2 * I - (41071083697133/25000000000000 : ℂ)
      * u * x ^ 2 - (39710788675467/100000000000000 : ℂ) * u * x * y ^ 3 * I ^ 2 -
      (3838415179/50000000000000 : ℂ) * u * x * y ^ 3 * I + (10295675045583/100000000000000 : ℂ)
      * u * x * y ^ 3 + (808171484987/100000000000000 : ℂ) * u * x * y ^ 2 * I ^ 2 +
      (99751793667/1250000000000 : ℂ) * u * x * y ^ 2 * I + (1464651550011/25000000000000 : ℂ) *
      u * x * y ^ 2 + (44906953620047/20000000000000 : ℂ) * u * x * y * I ^ 2 +
      (321267576408091/100000000000000 : ℂ) * u * x * y * I + (5167572721367/50000000000000 : ℂ)
      * u * x * y + (508207663723/156250000000 : ℂ) * u * x * I ^ 2 -
      (239777824843301/50000000000000 : ℂ) * u * x - (128594677950169/100000000000000 : ℂ) * u *
      y ^ 3 * I ^ 2 - (11875472235527/25000000000000 : ℂ) * u * y ^ 3 * I -
      (5976865614857/100000000000000 : ℂ) * u * y ^ 3 - (126412741109179/100000000000000 : ℂ) *
      u * y ^ 2 * I ^ 2 - (58411499316453/20000000000000 : ℂ) * u * y ^ 2 * I -
      (33953334760779/100000000000000 : ℂ) * u * y ^ 2 + (936480527449/10000000000000 : ℂ) * u *
      y * I ^ 2 + (45082316048801/25000000000000 : ℂ) * u * y * I -
      (40119819839601/100000000000000 : ℂ) * u * y - (18196376888259/100000000000000 : ℂ) * u *
      I ^ 2 - (36879658554273/20000000000000 : ℂ) * u * I - (456535864786217/100000000000000 :
      ℂ) * u - (338490266307/10000000000000 : ℂ) * v ^ 3 * x ^ 2 * y ^ 3 * I ^ 2 -
      (10444169960093/100000000000000 : ℂ) * v ^ 3 * x ^ 2 * y ^ 3 * I -
      (506545281469/12500000000000 : ℂ) * v ^ 3 * x ^ 2 * y ^ 3 - (3591881070769/10000000000000
      : ℂ) * v ^ 3 * x ^ 2 * y ^ 2 * I ^ 2 - (93239574754739/100000000000000 : ℂ) * v ^ 3 * x ^
      2 * y ^ 2 * I - (2915477416237/20000000000000 : ℂ) * v ^ 3 * x ^ 2 * y ^ 2 +
      (1634576630973/6250000000000 : ℂ) * v ^ 3 * x ^ 2 * y * I ^ 2 +
      (16664622404813/50000000000000 : ℂ) * v ^ 3 * x ^ 2 * y * I + (378430809373/1250000000000
      : ℂ) * v ^ 3 * x ^ 2 * y - (9073055749703/10000000000000 : ℂ) * v ^ 3 * x ^ 2 * I ^ 2 -
      (21502311671501/50000000000000 : ℂ) * v ^ 3 * x ^ 2 * I - (4730641965091/100000000000000 :
      ℂ) * v ^ 3 * x ^ 2 + (317162857803/2000000000000 : ℂ) * v ^ 3 * x * y ^ 3 * I ^ 2 -
      (682948785683/10000000000000 : ℂ) * v ^ 3 * x * y ^ 3 * I + (14808496594433/50000000000000
      : ℂ) * v ^ 3 * x * y ^ 3 + (44852308167809/100000000000000 : ℂ) * v ^ 3 * x * y ^ 2 * I ^
      2 + (192901847603/1562500000000 : ℂ) * v ^ 3 * x * y ^ 2 * I +
      (2288833190699/50000000000000 : ℂ) * v ^ 3 * x * y ^ 2 + (76119286348757/100000000000000 :
      ℂ) * v ^ 3 * x * y * I ^ 2 + (1987557231657/12500000000000 : ℂ) * v ^ 3 * x * y * I -
      (16973129801583/25000000000000 : ℂ) * v ^ 3 * x * y - (128594677950169/100000000000000 :
      ℂ) * v ^ 3 * x * I ^ 2 + (11875472235527/25000000000000 : ℂ) * v ^ 3 * x * I -
      (5976865614857/100000000000000 : ℂ) * v ^ 3 * x + (107238924380851/50000000000000 : ℂ) * v
      ^ 3 * y ^ 3 * I ^ 2 - (86923453803213/100000000000000 : ℂ) * v ^ 3 * y ^ 3 +
      (11044312565453/50000000000000 : ℂ) * v ^ 3 * y ^ 2 * I ^ 2 -
      (31068273083451/50000000000000 : ℂ) * v ^ 3 * y ^ 2 * I - (71312037006001/100000000000000
      : ℂ) * v ^ 3 * y ^ 2 - (6997940752327/20000000000000 : ℂ) * v ^ 3 * y * I ^ 2 +
      (9476366849237/12500000000000 : ℂ) * v ^ 3 * y * I + (21993209552863/50000000000000 : ℂ) *
      v ^ 3 * y - (2731542222451/4000000000000 : ℂ) * v ^ 3 * I ^ 2 +
      (1175512506257/6250000000000 : ℂ) * v ^ 3 * I + (8068926469569/25000000000000 : ℂ) * v ^ 3
      - (87794596713/3125000000000 : ℂ) * v ^ 2 * x ^ 2 * y ^ 3 * I ^ 2 -
      (5006702956521/50000000000000 : ℂ) * v ^ 2 * x ^ 2 * y ^ 3 * I -
      (7218624381049/100000000000000 : ℂ) * v ^ 2 * x ^ 2 * y ^ 3 - (37801692139/781250000000 :
      ℂ) * v ^ 2 * x ^ 2 * y ^ 2 * I ^ 2 - (10398680485741/20000000000000 : ℂ) * v ^ 2 * x ^ 2 *
      y ^ 2 * I - (2710616688841/50000000000000 : ℂ) * v ^ 2 * x ^ 2 * y ^ 2 +
      (519883823929/12500000000000 : ℂ) * v ^ 2 * x ^ 2 * y * I ^ 2 -
      (19270248606517/50000000000000 : ℂ) * v ^ 2 * x ^ 2 * y * I +
      (41028630044797/100000000000000 : ℂ) * v ^ 2 * x ^ 2 * y - (12839035322937/50000000000000
      : ℂ) * v ^ 2 * x ^ 2 * I ^ 2 + (136951935523789/100000000000000 : ℂ) * v ^ 2 * x ^ 2 * I +
      (10612153585797/25000000000000 : ℂ) * v ^ 2 * x ^ 2 + (3826908653059/50000000000000 : ℂ) *
      v ^ 2 * x * y ^ 3 * I ^ 2 - (11551867878787/100000000000000 : ℂ) * v ^ 2 * x * y ^ 3 * I +
      (27304385236093/100000000000000 : ℂ) * v ^ 2 * x * y ^ 3 - (1216184740677/3125000000000 :
      ℂ) * v ^ 2 * x * y ^ 2 * I ^ 2 - (2127461666753/25000000000000 : ℂ) * v ^ 2 * x * y ^ 2 *
      I + (28689333308717/100000000000000 : ℂ) * v ^ 2 * x * y ^ 2 -
      (65531146806159/20000000000000 : ℂ) * v ^ 2 * x * y * I ^ 2 +
      (7945687182333/50000000000000 : ℂ) * v ^ 2 * x * y * I - (1631698133859/4000000000000 : ℂ)
      * v ^ 2 * x * y - (126412741109179/100000000000000 : ℂ) * v ^ 2 * x * I ^ 2 +
      (58411499316453/20000000000000 : ℂ) * v ^ 2 * x * I - (33953334760779/100000000000000 : ℂ)
      * v ^ 2 * x + (11044312565453/50000000000000 : ℂ) * v ^ 2 * y ^ 3 * I ^ 2 +
      (31068273083451/50000000000000 : ℂ) * v ^ 2 * y ^ 3 * I - (71312037006001/100000000000000
      : ℂ) * v ^ 2 * y ^ 3 + (267614315598603/50000000000000 : ℂ) * v ^ 2 * y ^ 2 * I ^ 2 -
      (181178628030599/100000000000000 : ℂ) * v ^ 2 * y ^ 2 + (13849362485269/100000000000000 :
      ℂ) * v ^ 2 * y * I ^ 2 - (35194676667823/50000000000000 : ℂ) * v ^ 2 * y * I -
      (19438137749577/50000000000000 : ℂ) * v ^ 2 * y + (152936007280799/100000000000000 : ℂ) *
      v ^ 2 * I ^ 2 + (11167191295479/3125000000000 : ℂ) * v ^ 2 * I +
      (59256110268899/100000000000000 : ℂ) * v ^ 2 + (2734025542439/100000000000000 : ℂ) * v * x
      ^ 2 * y ^ 3 * I ^ 2 - (7081867231583/50000000000000 : ℂ) * v * x ^ 2 * y ^ 3 * I -
      (677420226631/12500000000000 : ℂ) * v * x ^ 2 * y ^ 3 + (9956300913069/100000000000000 :
      ℂ) * v * x ^ 2 * y ^ 2 * I ^ 2 - (17772359915079/100000000000000 : ℂ) * v * x ^ 2 * y ^ 2
      * I + (11459431683499/50000000000000 : ℂ) * v * x ^ 2 * y ^ 2 -
      (1539537700531/5000000000000 : ℂ) * v * x ^ 2 * y * I ^ 2 - (10962138399303/25000000000000
      : ℂ) * v * x ^ 2 * y * I - (41651919847/1562500000000 : ℂ) * v * x ^ 2 * y +
      (5532065182579/50000000000000 : ℂ) * v * x ^ 2 * I ^ 2 - (28181372030611/100000000000000 :
      ℂ) * v * x ^ 2 * I + (22509846082233/50000000000000 : ℂ) * v * x ^ 2 -
      (8521851282027/100000000000000 : ℂ) * v * x * y ^ 3 * I ^ 2 +
      (14032792159629/50000000000000 : ℂ) * v * x * y ^ 3 * I - (360706255563/50000000000000 :
      ℂ) * v * x * y ^ 3 + (2629418439363/50000000000000 : ℂ) * v * x * y ^ 2 * I ^ 2 -
      (33624171238593/50000000000000 : ℂ) * v * x * y ^ 2 * I + (6196677244441/20000000000000 :
      ℂ) * v * x * y ^ 2 - (847868074751/2500000000000 : ℂ) * v * x * y * I ^ 2 -
      (45435585315171/100000000000000 : ℂ) * v * x * y * I + (35606362932579/50000000000000 : ℂ)
      * v * x * y + (936480527449/10000000000000 : ℂ) * v * x * I ^ 2 -
      (45082316048801/25000000000000 : ℂ) * v * x * I - (40119819839601/100000000000000 : ℂ) * v
      * x - (6997940752327/20000000000000 : ℂ) * v * y ^ 3 * I ^ 2 -
      (9476366849237/12500000000000 : ℂ) * v * y ^ 3 * I + (21993209552863/50000000000000 : ℂ) *
      v * y ^ 3 + (13849362485269/100000000000000 : ℂ) * v * y ^ 2 * I ^ 2 +
      (35194676667823/50000000000000 : ℂ) * v * y ^ 2 * I - (19438137749577/50000000000000 : ℂ)
      * v * y ^ 2 + (14679318208173/2500000000000 : ℂ) * v * y * I ^ 2 -
      (21337875787943/10000000000000 : ℂ) * v * y + (229021663990821/100000000000000 : ℂ) * v *
      I ^ 2 - (85663815798569/25000000000000 : ℂ) * v * I + (1052823408853/25000000000000 : ℂ) *
      v - (517753519477/50000000000000 : ℂ) * x ^ 2 * y ^ 3 * I ^ 2 -
      (3689465459/100000000000000 : ℂ) * x ^ 2 * y ^ 3 * I - (129276650913/12500000000000 : ℂ) *
      x ^ 2 * y ^ 3 - (497165302891/50000000000000 : ℂ) * x ^ 2 * y ^ 2 * I ^ 2 +
      (14164434977013/100000000000000 : ℂ) * x ^ 2 * y ^ 2 * I + (7161925797299/100000000000000
      : ℂ) * x ^ 2 * y ^ 2 - (760313979001/12500000000000 : ℂ) * x ^ 2 * y * I ^ 2 -
      (34107370533249/50000000000000 : ℂ) * x ^ 2 * y * I - (10325298012867/50000000000000 : ℂ)
      * x ^ 2 * y + (3375114724181/12500000000000 : ℂ) * x ^ 2 * I ^ 2 +
      (64666349057873/50000000000000 : ℂ) * x ^ 2 * I - (183477005597627/100000000000000 : ℂ) *
      x ^ 2 + (237165039063/5000000000000 : ℂ) * x * y ^ 3 * I ^ 2 -
      (16807460624199/100000000000000 : ℂ) * x * y ^ 3 * I + (8814131477621/100000000000000 : ℂ)
      * x * y ^ 3 + (31140158744781/100000000000000 : ℂ) * x * y ^ 2 * I ^ 2 +
      (85601206149147/100000000000000 : ℂ) * x * y ^ 2 * I + (1866217778433/6250000000000 : ℂ) *
      x * y ^ 2 - (117112923089933/50000000000000 : ℂ) * x * y * I ^ 2 +
      (20814299435391/10000000000000 : ℂ) * x * y * I + (14713014866183/50000000000000 : ℂ) * x
      * y - (18196376888259/100000000000000 : ℂ) * x * I ^ 2 + (36879658554273/20000000000000 :
      ℂ) * x * I - (456535864786217/100000000000000 : ℂ) * x - (2731542222451/4000000000000 : ℂ)
      * y ^ 3 * I ^ 2 - (1175512506257/6250000000000 : ℂ) * y ^ 3 * I +
      (8068926469569/25000000000000 : ℂ) * y ^ 3 + (152936007280799/100000000000000 : ℂ) * y ^ 2
      * I ^ 2 - (11167191295479/3125000000000 : ℂ) * y ^ 2 * I + (59256110268899/100000000000000
      : ℂ) * y ^ 2 + (229021663990821/100000000000000 : ℂ) * y * I ^ 2 +
      (85663815798569/25000000000000 : ℂ) * y * I + (1052823408853/25000000000000 : ℂ) * y +
      (208812274920999/50000000000000 : ℂ) * I ^ 2 - (857503356628663/100000000000000 : ℂ)) * hu
    + (- (58881030733/5000000000000 : ℂ) * u ^ 3 * v ^ 2 * y ^ 2 * I ^ 2 +
      (472864496917/2500000000000 : ℂ) * u ^ 3 * v ^ 2 * y ^ 2 * I - (1845866763/156250000000 :
      ℂ) * u ^ 3 * v ^ 2 * y ^ 2 - (229109069/5000000000 : ℂ) * u ^ 3 * v ^ 2 * y * I +
      (421949907/2500000000 : ℂ) * u ^ 3 * v ^ 2 * y - (97297289441/1000000000000 : ℂ) * u ^ 3 *
      v * y ^ 2 * I ^ 2 + (76541332703/125000000000 : ℂ) * u ^ 3 * v * y ^ 2 * I -
      (11646549081/1250000000000 : ℂ) * u ^ 3 * v * y ^ 2 - (93751925293/5000000000000 : ℂ) * u
      ^ 3 * v * y * I ^ 2 - (154519443/2500000000000 : ℂ) * u ^ 3 * v * y * I +
      (300792530523/625000000000 : ℂ) * u ^ 3 * v * y + (229718491/5000000000 : ℂ) * u ^ 3 * v *
      I - (421951833/2500000000 : ℂ) * u ^ 3 * v + (315278281031/1250000000000 : ℂ) * u ^ 3 * y
      ^ 2 * I ^ 2 - (4800050338101/5000000000000 : ℂ) * u ^ 3 * y ^ 2 * I +
      (960822042493/5000000000000 : ℂ) * u ^ 3 * y ^ 2 - (516925814179/5000000000000 : ℂ) * u ^
      3 * y * I ^ 2 + (13076462160381/10000000000000 : ℂ) * u ^ 3 * y * I -
      (778476530537/2500000000000 : ℂ) * u ^ 3 * y - (780148957/200000000000 : ℂ) * u ^ 3 * I ^
      2 - (236605546197/1250000000000 : ℂ) * u ^ 3 * I + (4980833900709/5000000000000 : ℂ) * u ^
      3 + (2080171528399/10000000000000 : ℂ) * u ^ 2 * v ^ 2 * y ^ 2 * I ^ 2 -
      (32886119925907/100000000000000 : ℂ) * u ^ 2 * v ^ 2 * y ^ 2 * I -
      (2293010433339/12500000000000 : ℂ) * u ^ 2 * v ^ 2 * y ^ 2 - (54152492763/3125000000000 :
      ℂ) * u ^ 2 * v ^ 2 * y * I ^ 2 + (39115980335521/50000000000000 : ℂ) * u ^ 2 * v ^ 2 * y *
      I - (20711328341049/100000000000000 : ℂ) * u ^ 2 * v ^ 2 * y +
      (2734025542439/100000000000000 : ℂ) * u ^ 2 * v ^ 2 * I ^ 2 - (680968417/50000000000000 :
      ℂ) * u ^ 2 * v ^ 2 * I + (341784773369/12500000000000 : ℂ) * u ^ 2 * v ^ 2 -
      (3598258499621/10000000000000 : ℂ) * u ^ 2 * v * y ^ 2 * I ^ 2 +
      (121417609261919/100000000000000 : ℂ) * u ^ 2 * v * y ^ 2 * I +
      (3863854977187/20000000000000 : ℂ) * u ^ 2 * v * y ^ 2 + (9924218460199/50000000000000 :
      ℂ) * u ^ 2 * v * y * I ^ 2 + (31477868648119/50000000000000 : ℂ) * u ^ 2 * v * y * I +
      (4123608944763/50000000000000 : ℂ) * u ^ 2 * v * y + (3640637423853/100000000000000 : ℂ) *
      u ^ 2 * v * I ^ 2 + (113780699206841/100000000000000 : ℂ) * u ^ 2 * v * I +
      (10591968236669/100000000000000 : ℂ) * u ^ 2 * v + (1181706003111/12500000000000 : ℂ) * u
      ^ 2 * y ^ 2 * I ^ 2 - (85141453308373/50000000000000 : ℂ) * u ^ 2 * y ^ 2 * I +
      (4085141971037/5000000000000 : ℂ) * u ^ 2 * y ^ 2 + (42066785900919/12500000000000 : ℂ) *
      u ^ 2 * y * I ^ 2 + (198507041157523/100000000000000 : ℂ) * u ^ 2 * y * I +
      (23873709402493/25000000000000 : ℂ) * u ^ 2 * y - (191411415347691/50000000000000 : ℂ) * u
      ^ 2 * I ^ 2 + (20487606161063/10000000000000 : ℂ) * u ^ 2 * I +
      (159832608829/50000000000000 : ℂ) * u ^ 2 + (8163772284533/10000000000000 : ℂ) * u * v ^ 2
      * y ^ 2 * I ^ 2 + (4097144139373/10000000000000 : ℂ) * u * v ^ 2 * y ^ 2 * I +
      (26239144039883/50000000000000 : ℂ) * u * v ^ 2 * y ^ 2 + (3471379883749/50000000000000 :
      ℂ) * u * v ^ 2 * y * I ^ 2 + (118669828400957/100000000000000 : ℂ) * u * v ^ 2 * y * I +
      (88432063791733/100000000000000 : ℂ) * u * v ^ 2 * y - (3085272454587/100000000000000 : ℂ)
      * u * v ^ 2 * I ^ 2 - (47998300095789/50000000000000 : ℂ) * u * v ^ 2 * I -
      (4541862032193/50000000000000 : ℂ) * u * v ^ 2 + (51955281925829/100000000000000 : ℂ) * u
      * v * y ^ 2 * I ^ 2 + (47402034053247/25000000000000 : ℂ) * u * v * y ^ 2 * I +
      (157181282829/50000000000000 : ℂ) * u * v * y ^ 2 - (165333559812797/50000000000000 : ℂ) *
      u * v * y * I ^ 2 + (1214965904271/3125000000000 : ℂ) * u * v * y * I +
      (135863806770763/100000000000000 : ℂ) * u * v * y + (6003253525271/1562500000000 : ℂ) * u
      * v * I ^ 2 + (201227858874143/100000000000000 : ℂ) * u * v * I +
      (58476991347459/50000000000000 : ℂ) * u * v + (67906425347197/100000000000000 : ℂ) * u * y
      ^ 2 * I ^ 2 + (789283019/6250000000000 : ℂ) * u * y ^ 2 * I -
      (29466070862823/25000000000000 : ℂ) * u * y ^ 2 - (136611717415013/50000000000000 : ℂ) * u
      * y * I ^ 2 + (75493319379581/50000000000000 : ℂ) * u * y * I -
      (77067910609857/100000000000000 : ℂ) * u * y - (183408196873857/50000000000000 : ℂ) * u *
      I ^ 2 + (82863164325723/100000000000000 : ℂ) * u * I + (228214354637281/100000000000000 :
      ℂ) * u - (58881030733/5000000000000 : ℂ) * v ^ 2 * x ^ 3 * y ^ 2 * I ^ 2 -
      (472864496917/2500000000000 : ℂ) * v ^ 2 * x ^ 3 * y ^ 2 * I - (1845866763/156250000000 :
      ℂ) * v ^ 2 * x ^ 3 * y ^ 2 - (97297289441/1000000000000 : ℂ) * v ^ 2 * x ^ 3 * y * I ^ 2 -
      (76541332703/125000000000 : ℂ) * v ^ 2 * x ^ 3 * y * I - (11646549081/1250000000000 : ℂ) *
      v ^ 2 * x ^ 3 * y + (315278281031/1250000000000 : ℂ) * v ^ 2 * x ^ 3 * I ^ 2 +
      (4800050338101/5000000000000 : ℂ) * v ^ 2 * x ^ 3 * I + (960822042493/5000000000000 : ℂ) *
      v ^ 2 * x ^ 3 + (2080171528399/10000000000000 : ℂ) * v ^ 2 * x ^ 2 * y ^ 2 * I ^ 2 +
      (32886119925907/100000000000000 : ℂ) * v ^ 2 * x ^ 2 * y ^ 2 * I -
      (2293010433339/12500000000000 : ℂ) * v ^ 2 * x ^ 2 * y ^ 2 - (3598258499621/10000000000000
      : ℂ) * v ^ 2 * x ^ 2 * y * I ^ 2 - (121417609261919/100000000000000 : ℂ) * v ^ 2 * x ^ 2 *
      y * I + (3863854977187/20000000000000 : ℂ) * v ^ 2 * x ^ 2 * y +
      (1181706003111/12500000000000 : ℂ) * v ^ 2 * x ^ 2 * I ^ 2 +
      (85141453308373/50000000000000 : ℂ) * v ^ 2 * x ^ 2 * I + (4085141971037/5000000000000 :
      ℂ) * v ^ 2 * x ^ 2 + (8163772284533/10000000000000 : ℂ) * v ^ 2 * x * y ^ 2 * I ^ 2 -
      (4097144139373/10000000000000 : ℂ) * v ^ 2 * x * y ^ 2 * I +
      (26239144039883/50000000000000 : ℂ) * v ^ 2 * x * y ^ 2 + (51955281925829/100000000000000
      : ℂ) * v ^ 2 * x * y * I ^ 2 - (47402034053247/25000000000000 : ℂ) * v ^ 2 * x * y * I +
      (157181282829/50000000000000 : ℂ) * v ^ 2 * x * y + (67906425347197/100000000000000 : ℂ) *
      v ^ 2 * x * I ^ 2 - (789283019/6250000000000 : ℂ) * v ^ 2 * x * I -
      (29466070862823/25000000000000 : ℂ) * v ^ 2 * x + (130057690388931/50000000000000 : ℂ) * v
      ^ 2 * y ^ 2 * I ^ 2 - (293686818313493/100000000000000 : ℂ) * v ^ 2 * y ^ 2 +
      (9764863193483/50000000000000 : ℂ) * v ^ 2 * y * I ^ 2 + (91987539437659/50000000000000 :
      ℂ) * v ^ 2 * y * I - (69592038054081/100000000000000 : ℂ) * v ^ 2 * y -
      (5781312329911/20000000000000 : ℂ) * v ^ 2 * I ^ 2 - (10643263982669/6250000000000 : ℂ) *
      v ^ 2 * I + (21663904621723/50000000000000 : ℂ) * v ^ 2 + (229109069/5000000000 : ℂ) * v *
      x ^ 3 * y ^ 2 * I + (421949907/2500000000 : ℂ) * v * x ^ 3 * y ^ 2 -
      (93751925293/5000000000000 : ℂ) * v * x ^ 3 * y * I ^ 2 + (154519443/2500000000000 : ℂ) *
      v * x ^ 3 * y * I + (300792530523/625000000000 : ℂ) * v * x ^ 3 * y -
      (516925814179/5000000000000 : ℂ) * v * x ^ 3 * I ^ 2 - (13076462160381/10000000000000 : ℂ)
      * v * x ^ 3 * I - (778476530537/2500000000000 : ℂ) * v * x ^ 3 -
      (54152492763/3125000000000 : ℂ) * v * x ^ 2 * y ^ 2 * I ^ 2 -
      (39115980335521/50000000000000 : ℂ) * v * x ^ 2 * y ^ 2 * I -
      (20711328341049/100000000000000 : ℂ) * v * x ^ 2 * y ^ 2 + (9924218460199/50000000000000 :
      ℂ) * v * x ^ 2 * y * I ^ 2 - (31477868648119/50000000000000 : ℂ) * v * x ^ 2 * y * I +
      (4123608944763/50000000000000 : ℂ) * v * x ^ 2 * y + (42066785900919/12500000000000 : ℂ) *
      v * x ^ 2 * I ^ 2 - (198507041157523/100000000000000 : ℂ) * v * x ^ 2 * I +
      (23873709402493/25000000000000 : ℂ) * v * x ^ 2 + (3471379883749/50000000000000 : ℂ) * v *
      x * y ^ 2 * I ^ 2 - (118669828400957/100000000000000 : ℂ) * v * x * y ^ 2 * I +
      (88432063791733/100000000000000 : ℂ) * v * x * y ^ 2 - (165333559812797/50000000000000 :
      ℂ) * v * x * y * I ^ 2 - (1214965904271/3125000000000 : ℂ) * v * x * y * I +
      (135863806770763/100000000000000 : ℂ) * v * x * y - (136611717415013/50000000000000 : ℂ) *
      v * x * I ^ 2 - (75493319379581/50000000000000 : ℂ) * v * x * I -
      (77067910609857/100000000000000 : ℂ) * v * x + (9764863193483/50000000000000 : ℂ) * v * y
      ^ 2 * I ^ 2 - (91987539437659/50000000000000 : ℂ) * v * y ^ 2 * I -
      (69592038054081/100000000000000 : ℂ) * v * y ^ 2 + (582869548099299/50000000000000 : ℂ) *
      v * y * I ^ 2 - (164578001850503/25000000000000 : ℂ) * v * y -
      (13474216479013/4000000000000 : ℂ) * v * I ^ 2 + (39143507598123/25000000000000 : ℂ) * v *
      I - (20654769159591/20000000000000 : ℂ) * v - (229718491/5000000000 : ℂ) * x ^ 3 * y * I -
      (421951833/2500000000 : ℂ) * x ^ 3 * y - (780148957/200000000000 : ℂ) * x ^ 3 * I ^ 2 +
      (236605546197/1250000000000 : ℂ) * x ^ 3 * I + (4980833900709/5000000000000 : ℂ) * x ^ 3 +
      (2734025542439/100000000000000 : ℂ) * x ^ 2 * y ^ 2 * I ^ 2 + (680968417/50000000000000 :
      ℂ) * x ^ 2 * y ^ 2 * I + (341784773369/12500000000000 : ℂ) * x ^ 2 * y ^ 2 +
      (3640637423853/100000000000000 : ℂ) * x ^ 2 * y * I ^ 2 - (113780699206841/100000000000000
      : ℂ) * x ^ 2 * y * I + (10591968236669/100000000000000 : ℂ) * x ^ 2 * y -
      (191411415347691/50000000000000 : ℂ) * x ^ 2 * I ^ 2 - (20487606161063/10000000000000 : ℂ)
      * x ^ 2 * I + (159832608829/50000000000000 : ℂ) * x ^ 2 - (3085272454587/100000000000000 :
      ℂ) * x * y ^ 2 * I ^ 2 + (47998300095789/50000000000000 : ℂ) * x * y ^ 2 * I -
      (4541862032193/50000000000000 : ℂ) * x * y ^ 2 + (6003253525271/1562500000000 : ℂ) * x * y
      * I ^ 2 - (201227858874143/100000000000000 : ℂ) * x * y * I +
      (58476991347459/50000000000000 : ℂ) * x * y - (183408196873857/50000000000000 : ℂ) * x * I
      ^ 2 - (82863164325723/100000000000000 : ℂ) * x * I + (228214354637281/100000000000000 : ℂ)
      * x - (5781312329911/20000000000000 : ℂ) * y ^ 2 * I ^ 2 + (10643263982669/6250000000000 :
      ℂ) * y ^ 2 * I + (21663904621723/50000000000000 : ℂ) * y ^ 2 -
      (13474216479013/4000000000000 : ℂ) * y * I ^ 2 - (39143507598123/25000000000000 : ℂ) * y *
      I - (20654769159591/20000000000000 : ℂ) * y + (1061733915371319/50000000000000 : ℂ) * I ^
      2 - (485421017354981/50000000000000 : ℂ)) * hv
    + (- (2988923101393/5000000000000 : ℂ) * u ^ 3 * y ^ 3 + (682399257067/2500000000000 : ℂ) * u
      ^ 3 * y ^ 2 - (823036819819/5000000000000 : ℂ) * u ^ 3 * y - (780148957/200000000000 : ℂ)
      * u ^ 3 - (517753519477/50000000000000 : ℂ) * u ^ 2 * v ^ 3 +
      (1739694936657/100000000000000 : ℂ) * u ^ 2 * v ^ 2 - (488374881631/20000000000000 : ℂ) *
      u ^ 2 * v - (14544857604439/10000000000000 : ℂ) * u ^ 2 * y ^ 3 +
      (284257852617/195312500000 : ℂ) * u ^ 2 * y ^ 2 + (17909817051023/10000000000000 : ℂ) * u
      ^ 2 * y - (177910956450967/50000000000000 : ℂ) * u ^ 2 + (237165039063/5000000000000 : ℂ)
      * u * v ^ 3 + (14027443145097/50000000000000 : ℂ) * u * v ^ 2 +
      (74991189718739/50000000000000 : ℂ) * u * v - (149622186241869/100000000000000 : ℂ) * u *
      y ^ 3 - (27398480420619/12500000000000 : ℂ) * u * y ^ 2 - (12970167103737/12500000000000 :
      ℂ) * u * y - (385012770635973/100000000000000 : ℂ) * u - (2988923101393/5000000000000 : ℂ)
      * v ^ 3 * x ^ 3 - (14544857604439/10000000000000 : ℂ) * v ^ 3 * x ^ 2 -
      (149622186241869/100000000000000 : ℂ) * v ^ 3 * x - (2731542222451/4000000000000 : ℂ) * v
      ^ 3 + (682399257067/2500000000000 : ℂ) * v ^ 2 * x ^ 3 + (284257852617/195312500000 : ℂ) *
      v ^ 2 * x ^ 2 - (27398480420619/12500000000000 : ℂ) * v ^ 2 * x +
      (31007361407811/25000000000000 : ℂ) * v ^ 2 - (823036819819/5000000000000 : ℂ) * v * x ^ 3
      + (17909817051023/10000000000000 : ℂ) * v * x ^ 2 - (12970167103737/12500000000000 : ℂ) *
      v * x - (13479218498063/12500000000000 : ℂ) * v - (780148957/200000000000 : ℂ) * x ^ 3 -
      (517753519477/50000000000000 : ℂ) * x ^ 2 * y ^ 3 + (1739694936657/100000000000000 : ℂ) *
      x ^ 2 * y ^ 2 - (488374881631/20000000000000 : ℂ) * x ^ 2 * y -
      (177910956450967/50000000000000 : ℂ) * x ^ 2 + (237165039063/5000000000000 : ℂ) * x * y ^
      3 + (14027443145097/50000000000000 : ℂ) * x * y ^ 2 + (74991189718739/50000000000000 : ℂ)
      * x * y - (385012770635973/100000000000000 : ℂ) * x - (2731542222451/4000000000000 : ℂ) *
      y ^ 3 + (31007361407811/25000000000000 : ℂ) * y ^ 2 - (13479218498063/12500000000000 : ℂ)
      * y + (635273095146159/25000000000000 : ℂ)) * I_sq


/-- `|p(u, v, 1)| ≤ 67/10` on the two-torus. -/
theorem norm_cubicPoly_dehom_le (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖cubicPoly u v 1‖ ≤ 67 / 10 := by
  have hux : u * conj u = 1 := by
    rw [mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have hvy : v * conj v = 1 := by
    rw [mul_conj, Complex.normSq_eq_norm_sq, hv]; norm_num
  have key := key_identity u v (conj u) (conj v) hux hvy
  rw [cubicBar_conj, mul_conj, remPoly_eq] at key
  have hre := congrArg Complex.re key
  rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at hre
  have h1 := sosSum_re_nonneg u v
  have h2 := remCore_re_nonneg _ (remMonos_norm_le u v hu hv)
  have hns : ‖cubicPoly u v 1‖ ^ 2 ≤ (67 / 10) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hns

/-- `|p| ≤ 67/10` on the three-torus (homogeneity). -/
theorem norm_cubicPoly_le_of_torus (z₁ z₂ z₃ : ℂ) (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1)
    (h₃ : ‖z₃‖ = 1) : ‖cubicPoly z₁ z₂ z₃‖ ≤ 67 / 10 := by
  have hz₃ : z₃ ≠ 0 := by rintro rfl; simp at h₃
  have hfac : cubicPoly z₁ z₂ z₃ = z₃ ^ 3 * cubicPoly (z₁ / z₃) (z₂ / z₃) 1 := by
    unfold cubicPoly; field_simp
  rw [hfac, norm_mul, norm_pow, h₃, one_pow, one_mul]
  exact norm_cubicPoly_dehom_le _ _ (by rw [norm_div, h₁, h₃, div_one])
    (by rw [norm_div, h₂, h₃, div_one])

/-- `|p| ≤ 67/10` on the closed tridisc (maximum modulus in each variable). -/
theorem norm_cubicPoly_le (z₁ z₂ z₃ : ℂ) (h₁ : ‖z₁‖ ≤ 1) (h₂ : ‖z₂‖ ≤ 1) (h₃ : ‖z₃‖ ≤ 1) :
    ‖cubicPoly z₁ z₂ z₃‖ ≤ 67 / 10 := by
  have hd : ∀ (b c : ℂ), Differentiable ℂ (fun ζ => cubicPoly ζ b c) ∧
      Differentiable ℂ (fun ζ => cubicPoly b ζ c) ∧
      Differentiable ℂ (fun ζ => cubicPoly b c ζ) := by
    intro b c; unfold cubicPoly; refine ⟨?_, ?_, ?_⟩ <;> fun_prop
  have s₁ : ∀ b c d : ℂ, ‖b‖ = 1 → ‖c‖ = 1 → ‖d‖ ≤ 1 → ‖cubicPoly b c d‖ ≤ 67 / 10 :=
    fun b c d hb hc hd' => norm_le_of_norm_le_on_circle (hd b c).2.2
      (fun ζ hζ => norm_cubicPoly_le_of_torus b c ζ hb hc hζ) hd'
  have s₂ : ∀ b c d : ℂ, ‖b‖ = 1 → ‖c‖ ≤ 1 → ‖d‖ ≤ 1 → ‖cubicPoly b c d‖ ≤ 67 / 10 :=
    fun b c d hb hc hd' => norm_le_of_norm_le_on_circle (hd b d).2.1
      (fun ζ hζ => s₁ b ζ d hb hζ hd') hc
  exact norm_le_of_norm_le_on_circle (hd z₂ z₃).1 (fun ζ hζ => s₂ ζ z₂ z₃ hζ h₂ h₃) h₁

/-! ### Eight-dimensional commuting contractions -/

/-- The operator `T_1` on `ℂ⁸ = ℂ ⊕ ℂ³ ⊕ ℂ³ ⊕ ℂ` (graded weighted shift). -/
def opT0 : Matrix (Fin 8) (Fin 8) ℂ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
    ⟨491/1000, -33/500⟩, 0, 0, 0, 0, 0, 0, 0;
    ⟨-37/250, 653/1000⟩, 0, 0, 0, 0, 0, 0, 0;
    ⟨553/1000, 0⟩, 0, 0, 0, 0, 0, 0, 0;
    0, ⟨26919/50000, -2991/500000⟩, ⟨-13053721/108375000, -113920211/144500000⟩, ⟨58354612391/239725500000, -9584161/9589020000⟩, 0, 0, 0, 0;
    0, ⟨-1723813/9031250, -35051529/144500000⟩, ⟨275368409/7516890000, -1307833693/4421700000⟩, ⟨-36831512540323/207842008500000, 19745059412507/69280669500000⟩, 0, 0, 0, 0;
    0, ⟨20734408603/79908500000, 3841649373/15981700000⟩, ⟨-129875872981/69280669500000, 64636102205039/207842008500000⟩, ⟨23139478579309/36372351487500, -1118016560010649/3380489138250000⟩, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0]

/-- The operator `T_2` on `ℂ⁸ = ℂ ⊕ ℂ³ ⊕ ℂ³ ⊕ ℂ` (graded weighted shift). -/
def opT1 : Matrix (Fin 8) (Fin 8) ℂ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
    ⟨-303/1000, 197/500⟩, 0, 0, 0, 0, 0, 0, 0;
    ⟨867/1000, 0⟩, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, ⟨-132601/433500, 58823/108375⟩, ⟨6351887/79908500, -164308591/479451000⟩, 0, 0, 0, 0;
    0, ⟨88733/289000, 156529/289000⟩, ⟨-44417347/83521000, -40877/44217000⟩, ⟨-30309760111/207842008500, -16824902413/59383431000⟩, 0, 0, 0, 0;
    0, ⟨497503/6392680, 27300851/79908500⟩, ⟨58480200493/415684017000, -11718569507/41568401700⟩, ⟨-13820888824241/19156105116750, 17243456971/3380489138250⟩, 0, 0, 0, 0;
    0, 0, 0, 0, ⟨-303/1000, -197/500⟩, ⟨-867/1000, 0⟩, 0, 0]

/-- The operator `T_3` on `ℂ⁸ = ℂ ⊕ ℂ³ ⊕ ℂ³ ⊕ ℂ` (graded weighted shift). -/
def opT2 : Matrix (Fin 8) (Fin 8) ℂ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, ⟨26919/50000, 997/200000⟩, ⟨16509323/86700000, -14040751/57800000⟩, ⟨24841619893/95890200000, -23095531919/95890200000⟩, 0, 0, 0, 0;
    0, ⟨2080739/17340000, -9109589/11560000⟩, ⟨95112803/2505630000, 8863241267/30067560000⟩, ⟨9838745947/16627360680000, 302637402859/978080040000⟩, 0, 0, 0, 0;
    0, ⟨23381515387/95890200000, 50205929/95890200000⟩, ⟨14566925298287/83136803400000, 23563916534009/83136803400000⟩, ⟨607477235667637/957805255837500, 1091148716122523/3283903734300000⟩, 0, 0, 0, 0;
    0, 0, 0, 0, ⟨491/1000, 33/500⟩, ⟨37/250, 653/1000⟩, ⟨553/1000, 0⟩, 0]

theorem opT0_mul_opT1 : opT0 * opT1 = opT1 * opT0 := by
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_eight, Complex.ext_iff] <;> norm_num

theorem opT0_mul_opT2 : opT0 * opT2 = opT2 * opT0 := by
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [opT0, opT2, Matrix.mul_apply, Fin.sum_univ_eight, Complex.ext_iff] <;> norm_num

theorem opT1_mul_opT2 : opT1 * opT2 = opT2 * opT1 := by
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_eight, Complex.ext_iff] <;> norm_num

/-- Factor of the Cholesky-type certificate for `1 - T_1ᴴ T_1`. -/
def cholB0 : Matrix (Fin 8) (Fin 8) ℂ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, ⟨-81890418239212926913412/508348643942254830672357, 96425231238056074937017/169449547980751610224119⟩, ⟨-104086171929731960379532085/281116800100066921361813421, 27488194182764370382199503/40159542871438131623116203⟩, 0, 0, 0, 0;
    0, 0, 1, ⟨79671773405808412629124318396/166671457525272530755162812007, -47159655274503054986351122412/166671457525272530755162812007⟩, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1]

/-- Diagonal of the certificate for `1 - T_1ᴴ T_1`. -/
def cholD0 : Fin 8 → ℝ := ![441/1000000, 195443538616783864157/399085523265625000000, 301395040732861719267925519/42310874332601754066521617824, 2807545210894993533131466472101/184338632022951419015210070079742, 0, 1, 1, 1]

theorem one_sub_opT0 : 1 - (opT0)ᴴ * opT0
    = (cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0 := by
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.mul_apply, Fin.sum_univ_eight, Complex.ext_iff,
      Matrix.one_apply, Matrix.diagonal_apply] <;> norm_num

theorem isContraction_opT0 : IsContraction opT0 := by
  unfold IsContraction
  rw [one_sub_opT0]
  refine PosSemidef.conjTranspose_mul_mul_same (PosSemidef.diagonal fun k =>
    Complex.zero_le_real.mpr (by fin_cases k <;> norm_num [cholD0])) _

/-- Factor of the Cholesky-type certificate for `1 - T_2ᴴ T_2`. -/
def cholB1 : Matrix (Fin 8) (Fin 8) ℂ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, ⟨16551972720279057845/32525262531685853001, -14466035935272322594/32525262531685853001⟩, ⟨441966989452254121849/856498580001060795693, -8776198865029599006299/17986470180022276709553⟩, 0, 0, 0, 0;
    0, 0, 1, ⟨1849242873241624602277276957/17844533215214710114941636505, -1993155645962012532313366177/35689066430429420229883273010⟩, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, ⟨-867/2485, 113866/250985⟩, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1]

/-- Diagonal of the certificate for `1 - T_2ᴴ T_2`. -/
def cholD1 : Fin 8 → ℝ := ![633/500000, 12504906778810401/25541473489000000, 6453719065177110348984317/1057477598061436295695012500, 140427416058659348151212315563/19736053736027469387125449974530, 150591/200000, 422/250985, 1, 1]

theorem one_sub_opT1 : 1 - (opT1)ᴴ * opT1
    = (cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1 := by
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.mul_apply, Fin.sum_univ_eight, Complex.ext_iff,
      Matrix.one_apply, Matrix.diagonal_apply] <;> norm_num

theorem isContraction_opT1 : IsContraction opT1 := by
  unfold IsContraction
  rw [one_sub_opT1]
  refine PosSemidef.conjTranspose_mul_mul_same (PosSemidef.diagonal fun k =>
    Complex.zero_le_real.mpr (by fin_cases k <;> norm_num [cholD1])) _

/-- Factor of the Cholesky-type certificate for `1 - T_3ᴴ T_3`. -/
def cholB2 : Matrix (Fin 8) (Fin 8) ℂ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, ⟨5551056143350834436557/1015129008983604107673, -170954412977077885886/1015129008983604107673⟩, ⟨-604188473712865282523935/187122113989311023847723, 465793365835188942034649/561366341967933071543169⟩, 0, 0, 0, 0;
    0, 0, 1, ⟨-2762657405074178284157617211/5173026654276108179191737550, 4655332374172340395834588369/36211186579932757254342162850⟩, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, ⟨-115766/754563, -310855/754563⟩, ⟨-271523/754563, 12166/251521⟩, 0;
    0, 0, 0, 0, 0, 1, ⟨-5846/21875, 51587/43750⟩, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1]

/-- Diagonal of the certificate for `1 - T_3ᴴ T_3`. -/
def cholD2 : Fin 8 → ℝ := ![0, 390284124945637873/25541473489000000000, 1309627001082559032706769/5280701104732708568114946, 436823712680375996105660491387/20024786178702814761651216056050, 754563/1000000, 306250/754563, 9/6250, 1]

theorem one_sub_opT2 : 1 - (opT2)ᴴ * opT2
    = (cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2 := by
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.mul_apply, Fin.sum_univ_eight, Complex.ext_iff,
      Matrix.one_apply, Matrix.diagonal_apply] <;> norm_num

theorem isContraction_opT2 : IsContraction opT2 := by
  unfold IsContraction
  rw [one_sub_opT2]
  refine PosSemidef.conjTranspose_mul_mul_same (PosSemidef.diagonal fun k =>
    Complex.zero_le_real.mpr (by fin_cases k <;> norm_num [cholD2])) _

/-- The cyclic vector `e₀`. -/
def vecE0 : Fin 8 → ℂ := ![1, 0, 0, 0, 0, 0, 0, 0]

/-- The top vector `e₇`. -/
def vecE7 : Fin 8 → ℂ := ![0, 0, 0, 0, 0, 0, 0, 1]

/-- The exact value `p(T) e₀ = valC · e₇`. -/
def valC : ℂ := ⟨419540591/50000000, -118643/25000000⟩

/-- The commuting triple. -/
def opT : Fin 3 → Matrix (Fin 8) (Fin 8) ℂ := ![opT0, opT1, opT2]

theorem opT_pairwiseCommute : PairwiseCommute opT := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Commute.refl _
  · exact opT0_mul_opT1
  · exact opT0_mul_opT2
  · exact opT0_mul_opT1.symm
  · exact Commute.refl _
  · exact opT1_mul_opT2
  · exact opT0_mul_opT2.symm
  · exact opT1_mul_opT2.symm
  · exact Commute.refl _

theorem isContraction_opT (i : Fin 3) : IsContraction (opT i) := by
  fin_cases i
  · exact isContraction_opT0
  · exact isContraction_opT1
  · exact isContraction_opT2

theorem step_e0_0 : opT0 *ᵥ vecE0 = ![0, ⟨491/1000, -33/500⟩, ⟨-37/250, 653/1000⟩, ⟨553/1000, 0⟩, 0, 0, 0, 0] := by
  funext a
  fin_cases a <;> norm_num [opT0, opT1, opT2, vecE0, mulVec, dotProduct, Fin.sum_univ_eight,
    Complex.ext_iff]

theorem step_e0_1 : opT1 *ᵥ vecE0 = ![0, ⟨-303/1000, 197/500⟩, ⟨867/1000, 0⟩, 0, 0, 0, 0, 0] := by
  funext a
  fin_cases a <;> norm_num [opT0, opT1, opT2, vecE0, mulVec, dotProduct, Fin.sum_univ_eight,
    Complex.ext_iff]

theorem step_e0_2 : opT2 *ᵥ vecE0 = ![0, 1, 0, 0, 0, 0, 0, 0] := by
  funext a
  fin_cases a <;> norm_num [opT0, opT1, opT2, vecE0, mulVec, dotProduct, Fin.sum_univ_eight,
    Complex.ext_iff]

theorem step_00 : opT0 *ᵥ ![0, ⟨491/1000, -33/500⟩, ⟨-37/250, 653/1000⟩, ⟨553/1000, 0⟩, 0, 0, 0, 0]
    = ![0, 0, 0, 0, ⟨465599/500000, -997/1000000⟩, ⟨-4335953/216750000, 102997079/867000000⟩, ⟨46711397141/159817000000, -61965044503/479451000000⟩, 0] := by
  funext a
  fin_cases a <;> norm_num [opT0, opT1, opT2, vecE0, mulVec, dotProduct, Fin.sum_univ_eight,
    Complex.ext_iff]

theorem step_11 : opT1 *ᵥ ![0, ⟨-303/1000, 197/500⟩, ⟨867/1000, 0⟩, 0, 0, 0, 0, 0]
    = ![0, 0, 0, 0, ⟨-132601/500000, 58823/125000⟩, ⟨-110905283/144500000, -9524341/216750000⟩, ⟨-8682383473/239725500000, -76058714269/239725500000⟩, 0] := by
  funext a
  fin_cases a <;> norm_num [opT0, opT1, opT2, vecE0, mulVec, dotProduct, Fin.sum_univ_eight,
    Complex.ext_iff]

theorem step_22 : opT2 *ᵥ ![0, 1, 0, 0, 0, 0, 0, 0]
    = ![0, 0, 0, 0, ⟨26919/50000, 997/200000⟩, ⟨2080739/17340000, -9109589/11560000⟩, ⟨23381515387/95890200000, 50205929/95890200000⟩, 0] := by
  funext a
  fin_cases a <;> norm_num [opT0, opT1, opT2, vecE0, mulVec, dotProduct, Fin.sum_univ_eight,
    Complex.ext_iff]

theorem step_01 : opT0 *ᵥ ![0, ⟨-303/1000, 197/500⟩, ⟨867/1000, 0⟩, 0, 0, 0, 0, 0]
    = ![0, 0, 0, 0, ⟨-132601/500000, -469587/1000000⟩, ⟨147556/796875, -223809551/867000000⟩, ⟨-27960901889/159817000000, 143367753547/479451000000⟩, 0] := by
  funext a
  fin_cases a <;> norm_num [opT0, opT1, opT2, vecE0, mulVec, dotProduct, Fin.sum_univ_eight,
    Complex.ext_iff]

theorem step_12 : opT1 *ᵥ ![0, 1, 0, 0, 0, 0, 0, 0]
    = ![0, 0, 0, 0, 0, ⟨88733/289000, 156529/289000⟩, ⟨497503/6392680, 27300851/79908500⟩, 0] := by
  funext a
  fin_cases a <;> norm_num [opT0, opT1, opT2, vecE0, mulVec, dotProduct, Fin.sum_univ_eight,
    Complex.ext_iff]

theorem step_02 : opT0 *ᵥ ![0, 1, 0, 0, 0, 0, 0, 0]
    = ![0, 0, 0, 0, ⟨26919/50000, -2991/500000⟩, ⟨-1723813/9031250, -35051529/144500000⟩, ⟨20734408603/79908500000, 3841649373/15981700000⟩, 0] := by
  funext a
  fin_cases a <;> norm_num [opT0, opT1, opT2, vecE0, mulVec, dotProduct, Fin.sum_univ_eight,
    Complex.ext_iff]

theorem step_000 : opT0 *ᵥ ![0, 0, 0, 0, ⟨465599/500000, -997/1000000⟩, ⟨-4335953/216750000, 102997079/867000000⟩, ⟨46711397141/159817000000, -61965044503/479451000000⟩, 0]
    = ![0, 0, 0, 0, 0, 0, 0, ⟨465599/500000, -997/1000000⟩] := by
  funext a
  fin_cases a <;> norm_num [opT0, opT1, opT2, vecE0, mulVec, dotProduct, Fin.sum_univ_eight,
    Complex.ext_iff]

theorem step_111 : opT1 *ᵥ ![0, 0, 0, 0, ⟨-132601/500000, 58823/125000⟩, ⟨-110905283/144500000, -9524341/216750000⟩, ⟨-8682383473/239725500000, -76058714269/239725500000⟩, 0]
    = ![0, 0, 0, 0, 0, 0, 0, ⟨465599/500000, 0⟩] := by
  funext a
  fin_cases a <;> norm_num [opT0, opT1, opT2, vecE0, mulVec, dotProduct, Fin.sum_univ_eight,
    Complex.ext_iff]

theorem step_222 : opT2 *ᵥ ![0, 0, 0, 0, ⟨26919/50000, 997/200000⟩, ⟨2080739/17340000, -9109589/11560000⟩, ⟨23381515387/95890200000, 50205929/95890200000⟩, 0]
    = ![0, 0, 0, 0, 0, 0, 0, ⟨465599/500000, 0⟩] := by
  funext a
  fin_cases a <;> norm_num [opT0, opT1, opT2, vecE0, mulVec, dotProduct, Fin.sum_univ_eight,
    Complex.ext_iff]

theorem step_001 : opT0 *ᵥ ![0, 0, 0, 0, ⟨-132601/500000, -469587/1000000⟩, ⟨147556/796875, -223809551/867000000⟩, ⟨-27960901889/159817000000, 143367753547/479451000000⟩, 0]
    = ![0, 0, 0, 0, 0, 0, 0, ⟨-132601/500000, -469587/1000000⟩] := by
  funext a
  fin_cases a <;> norm_num [opT0, opT1, opT2, vecE0, mulVec, dotProduct, Fin.sum_univ_eight,
    Complex.ext_iff]

theorem step_112 : opT1 *ᵥ ![0, 0, 0, 0, 0, ⟨88733/289000, 156529/289000⟩, ⟨497503/6392680, 27300851/79908500⟩, 0]
    = ![0, 0, 0, 0, 0, 0, 0, ⟨-266199/1000000, -469587/1000000⟩] := by
  funext a
  fin_cases a <;> norm_num [opT0, opT1, opT2, vecE0, mulVec, dotProduct, Fin.sum_univ_eight,
    Complex.ext_iff]

theorem step_011 : opT0 *ᵥ ![0, 0, 0, 0, ⟨-132601/500000, 58823/125000⟩, ⟨-110905283/144500000, -9524341/216750000⟩, ⟨-8682383473/239725500000, -76058714269/239725500000⟩, 0]
    = ![0, 0, 0, 0, 0, 0, 0, ⟨-132601/500000, 58823/125000⟩] := by
  funext a
  fin_cases a <;> norm_num [opT0, opT1, opT2, vecE0, mulVec, dotProduct, Fin.sum_univ_eight,
    Complex.ext_iff]

theorem step_122 : opT1 *ᵥ ![0, 0, 0, 0, ⟨26919/50000, 997/200000⟩, ⟨2080739/17340000, -9109589/11560000⟩, ⟨23381515387/95890200000, 50205929/95890200000⟩, 0]
    = ![0, 0, 0, 0, 0, 0, 0, ⟨-132601/500000, 469587/1000000⟩] := by
  funext a
  fin_cases a <;> norm_num [opT0, opT1, opT2, vecE0, mulVec, dotProduct, Fin.sum_univ_eight,
    Complex.ext_iff]

theorem step_002 : opT0 *ᵥ ![0, 0, 0, 0, ⟨26919/50000, -2991/500000⟩, ⟨-1723813/9031250, -35051529/144500000⟩, ⟨20734408603/79908500000, 3841649373/15981700000⟩, 0]
    = ![0, 0, 0, 0, 0, 0, 0, ⟨26919/50000, -2991/500000⟩] := by
  funext a
  fin_cases a <;> norm_num [opT0, opT1, opT2, vecE0, mulVec, dotProduct, Fin.sum_univ_eight,
    Complex.ext_iff]

theorem step_022 : opT0 *ᵥ ![0, 0, 0, 0, ⟨26919/50000, 997/200000⟩, ⟨2080739/17340000, -9109589/11560000⟩, ⟨23381515387/95890200000, 50205929/95890200000⟩, 0]
    = ![0, 0, 0, 0, 0, 0, 0, ⟨26919/50000, 997/200000⟩] := by
  funext a
  fin_cases a <;> norm_num [opT0, opT1, opT2, vecE0, mulVec, dotProduct, Fin.sum_univ_eight,
    Complex.ext_iff]

/-- The coefficient `w = (-3 + 48 i)/25`. -/
def coefW : ℂ := ⟨-3/25, 48/25⟩

/-- The coefficient `w̄`. -/
def coefWb : ℂ := ⟨-3/25, -48/25⟩

/-- The coefficient `c = (86 + 43 i)/50`. -/
def coefU : ℂ := ⟨43/25, 43/50⟩

/-- The coefficient `c̄`. -/
def coefUb : ℂ := ⟨43/25, -43/50⟩

theorem coefW_eq : coefW = (-3/25 : ℂ) + 48/25 * I := by apply Complex.ext <;> norm_num [coefW]
theorem coefWb_eq : coefWb = (-3/25 : ℂ) - 48/25 * I := by apply Complex.ext <;> norm_num [coefWb]
theorem coefU_eq : coefU = (43/25 : ℂ) + 43/50 * I := by apply Complex.ext <;> norm_num [coefU]
theorem coefUb_eq : coefUb = (43/25 : ℂ) - 43/50 * I := by apply Complex.ext <;> norm_num [coefUb]

/-- The cubic as an element of `ℂ[z₀, z₁, z₂]`. -/
def cubicMv : MvPolynomial (Fin 3) ℂ :=
  X 0 * X 0 * X 0 + X 1 * X 1 * X 1 + X 2 * X 2 * X 2
    + C coefW * (X 0 * X 0 * X 1 + X 1 * X 1 * X 2)
    + C coefWb * (X 0 * X 1 * X 1 + X 1 * X 2 * X 2)
    + C coefU * (X 0 * X 0 * X 2) + C coefUb * (X 0 * X 2 * X 2)

theorem eval_cubicMv (z : Fin 3 → ℂ) : eval z cubicMv = cubicPoly (z 0) (z 1) (z 2) := by
  simp only [cubicMv, cubicPoly, coefW_eq, coefWb_eq, coefU_eq, coefUb_eq, map_add, map_mul, eval_X,
    eval_C]
  ring

theorem polyEval_cubicMv_vecE0 : polyEval opT cubicMv *ᵥ vecE0 = valC • vecE7 := by
  have hT := opT_pairwiseCommute
  have h0 : opT 0 = opT0 := rfl
  have h1 : opT 1 = opT1 := rfl
  have h2 : opT 2 = opT2 := rfl
  simp only [cubicMv, polyEval_add hT, polyEval_C_mul hT]
  simp only [polyEval_mul hT, polyEval_X hT, add_mulVec, smul_mulVec, ← mulVec_mulVec, h0, h1, h2]
  simp only [step_e0_0, step_e0_1, step_e0_2, step_00, step_11, step_22, step_01, step_12, step_02, step_000, step_111, step_222, step_001, step_112, step_011, step_122, step_002, step_022]
  funext a
  fin_cases a <;> norm_num [vecE7, valC, coefW, coefWb, coefU, coefUb, Complex.ext_iff]

/-! ### The von Neumann ratio -/

theorem vecNorm_vecE0 : vecNorm vecE0 = 1 := by
  simp [vecNorm, vecE0, Fin.sum_univ_eight]

theorem vecNorm_smul_vecE7 (c : ℂ) : vecNorm (c • vecE7) = ‖c‖ := by
  simp [vecNorm, vecE7, Fin.sum_univ_eight]

/-- `cubicMv` is homogeneous of degree `3`. -/
theorem cubicMv_isHomogeneous : cubicMv.IsHomogeneous 3 := by
  have hX : ∀ i : Fin 3, (X i : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
    fun i => isHomogeneous_X ℂ i
  have h3 : ∀ i j k : Fin 3, (X i * X j * X k : MvPolynomial (Fin 3) ℂ).IsHomogeneous 3 :=
    fun i j k => ((hX i).mul (hX j)).mul (hX k)
  have hC : ∀ c : ℂ, (C c : MvPolynomial (Fin 3) ℂ).IsHomogeneous 0 := fun c => isHomogeneous_C _ _
  have hCm : ∀ (c : ℂ) (q : MvPolynomial (Fin 3) ℂ), q.IsHomogeneous 3 →
      (C c * q).IsHomogeneous 3 := fun c q hq => by simpa using (hC c).mul hq
  unfold cubicMv
  exact (((((((h3 0 0 0).add (h3 1 1 1)).add (h3 2 2 2)).add
    (hCm _ _ ((h3 0 0 1).add (h3 1 1 2)))).add (hCm _ _ ((h3 0 1 1).add (h3 1 2 2)))).add
    (hCm _ _ (h3 0 0 2))).add (hCm _ _ (h3 0 2 2)))

theorem norm_valC_ge : (335 / 40 : ℝ) ≤ ‖valC‖ := by
  have h : (335 / 40 : ℝ) ^ 2 ≤ ‖valC‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; norm_num [valC]
  exact (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).mp h

/-- The von Neumann ratio `‖p(T) e₀‖ / sup_{𝔻̄³} |p|` bound `‖valC‖ / (67/10)` is attained by an
explicit commuting triple of contractions on `ℂ⁸`. -/
theorem cubic_ratio_mem_vonNeumannRatios : ‖valC‖ / (67 / 10) ∈ vonNeumannRatios 3 := by
  refine ⟨Fin 8, inferInstance, inferInstance, opT, C (((10 / 67 : ℝ)) : ℂ) * cubicMv, vecE0,
    opT_pairwiseCommute, isContraction_opT, fun z hz => ?_, vecNorm_vecE0.le, ?_⟩
  · rw [eval_mul, eval_C, eval_cubicMv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
    have := norm_cubicPoly_le _ _ _ (hz 0) (hz 1) (hz 2)
    linarith
  · rw [polyEval_C_mul opT_pairwiseCommute, smul_mulVec, polyEval_cubicMv_vecE0, smul_smul,
      vecNorm_smul_vecE7, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    ring

theorem five_fourths_le_cubic_ratio : (5 / 4 : ℝ) ≤ ‖valC‖ / (67 / 10) := by
  rw [le_div_iff₀ (by norm_num)]
  linarith [norm_valC_ge]

/-- **`C(3) ≥ 5/4`.**  The tridisc von Neumann constant is at least `5/4`, via the homogeneous
cubic `cubicMv` and the commuting contractions `opT` on `ℂ⁸`. -/
theorem vonNeumannConstant_three_ge_five_fourths :
    ENNReal.ofReal (5 / 4) ≤ vonNeumannConstant 3 :=
  (ENNReal.ofReal_le_ofReal five_fourths_le_cubic_ratio).trans
    (le_vonNeumannConstant cubic_ratio_mem_vonNeumannRatios)

/-- The bound `5/4` exceeds the degree-two value `(1/3) √((35 + 13√13)/6) ≈ 1.23132`. -/
theorem sqrt13Ratio_lt_five_fourths : HolbrookDeformedQuadratic.sqrt13Ratio < 5 / 4 := by
  have := HolbrookDeformedQuadratic.sqrt13Ratio_bounds.2.2
  linarith

/-- Tensor tower: `C(3m) ≥ (5/4)^m`. -/
theorem five_fourths_pow_le_vonNeumannConstant (m : ℕ) :
    ENNReal.ofReal ((5 / 4 : ℝ) ^ m) ≤ vonNeumannConstant (3 * m) :=
  (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) five_fourths_le_cubic_ratio m)).trans
    (le_vonNeumannConstant
      (HolbrookDeformedQuadratic.pow_mem_vonNeumannRatios_three cubic_ratio_mem_vonNeumannRatios m))

end

end TridiskLargeDegreeProbe
end OperatorTheoryNotes
