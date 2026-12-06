import OddZetaConditional.UniformAdjacentQQRHAttachment

/-!
# Exact zero-angular obstruction to arithmetic-slope QQRH

PREPARED_SOURCE: the initial source was prepared by static inspection.
Matching native work-check outcomes are recorded separately for their exact
source snapshots.
Import interfaces were read at attack-on-stokes commit
851a9a5264005b431043239723190961739663a4.

For a positive arithmetic cost gamma, QQRH at slope sqrt(1/gamma)
is exactly the assertion that every actual zeta zero in the open critical
strip satisfies gamma * y^2 - x^2 >= 0, where x = Re(rho) - 1/2 and
y = Im(rho). Clearing the previous reduced denominator gives the exact
integer-coefficient cone Delta * y^2 - q_previous * x^2 >= 0.

The normalized zero defect x^2 / (x^2 + y^2) is zero at the center by
the field's totalized division. It is bounded by the rational arithmetic
defect 1 - score precisely when that cone inequality holds.

No arithmetic admission, native QQRH assertion, supremum realization, or
operator identification is assumed or proved by these identities alone.
Every equivalence retains the actual Mathlib zeta predicate. No research
axiom or omitted proof is introduced.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.UniformAdjacentQQRHObstruction

open UniformAdjacentAdmission UniformAdjacentSaturation
open UniformAdjacentQQRHAttachment

/-- Normalized horizontal squared displacement, with value zero at (0,0). -/
def horizontalDefect (x y : ℝ) : ℝ :=
  x ^ 2 / (x ^ 2 + y ^ 2)

theorem horizontalDefect_zero : horizontalDefect 0 0 = 0 := by
  norm_num [horizontalDefect]

theorem horizontalDefect_nonneg (x y : ℝ) : 0 ≤ horizontalDefect x y :=
  div_nonneg (sq_nonneg x) (add_nonneg (sq_nonneg x) (sq_nonneg y))

theorem horizontalDefect_le_one (x y : ℝ) : horizontalDefect x y ≤ 1 := by
  by_cases hzero : x ^ 2 + y ^ 2 = 0
  · simp [horizontalDefect, hzero]
  · have hden : 0 < x ^ 2 + y ^ 2 := by
      by_contra hn
      have hle : x ^ 2 + y ^ 2 ≤ 0 := le_of_not_gt hn
      exact hzero (le_antisymm hle (add_nonneg (sq_nonneg x) (sq_nonneg y)))
    change x ^ 2 / (x ^ 2 + y ^ 2) ≤ 1
    rw [div_le_iff₀ hden]
    nlinarith only [sq_nonneg y]

/-- Clearing the normalized angular fraction remains valid at the center. -/
theorem horizontalDefect_le_cost_fraction_iff
    (gamma x y : ℝ) (hgamma : 0 < gamma) :
    horizontalDefect x y ≤ gamma / (1 + gamma) ↔ x ^ 2 ≤ gamma * y ^ 2 := by
  have hgden : 0 < 1 + gamma := by linarith only [hgamma]
  by_cases hzero : x ^ 2 + y ^ 2 = 0
  · have hx : x ^ 2 = 0 := by nlinarith only [hzero, sq_nonneg x, sq_nonneg y]
    have hy : y ^ 2 = 0 := by nlinarith only [hzero, sq_nonneg x, sq_nonneg y]
    rw [horizontalDefect, hx, hy]
    constructor
    · intro _
      simpa only [mul_zero] using (le_refl (0 : ℝ))
    · intro _
      simpa only [zero_add, zero_div] using div_nonneg hgamma.le hgden.le
  · have hden : 0 < x ^ 2 + y ^ 2 := by
      by_contra hn
      have hle : x ^ 2 + y ^ 2 ≤ 0 := le_of_not_gt hn
      exact hzero (le_antisymm hle (add_nonneg (sq_nonneg x) (sq_nonneg y)))
    unfold horizontalDefect
    rw [div_le_div_iff₀ hden hgden]
    constructor <;> intro h <;> nlinarith only [h]

/-- Exact squaring of the open wedge; nonnegative absolute values fix the sign. -/
theorem abs_wedge_iff_squared_wedge
    (m x y : ℝ) (hm : 0 < m) :
    |y| < m * |x| ↔ y ^ 2 < m ^ 2 * x ^ 2 := by
  have hmx : (m * |x|) ^ 2 = m ^ 2 * x ^ 2 := by
    rw [mul_pow, sq_abs]
  have hy : |y| ^ 2 = y ^ 2 := sq_abs y
  constructor
  · intro h
    have hsum : 0 < m * |x| + |y| := by linarith only [h, abs_nonneg y]
    have hprod : 0 < (m * |x| - |y|) * (m * |x| + |y|) :=
      mul_pos (sub_pos.mpr h) hsum
    nlinarith only [hprod, hmx, hy]
  · intro h
    by_contra hn
    have hle : m * |x| ≤ |y| := le_of_not_gt hn
    have hsum : 0 ≤ |y| + m * |x| :=
      add_nonneg (abs_nonneg y) (mul_nonneg hm.le (abs_nonneg x))
    have hprod : 0 ≤ (|y| - m * |x|) * (|y| + m * |x|) :=
      mul_nonneg (sub_nonneg.mpr hle) hsum
    nlinarith only [h, hprod, hmx, hy]

/-- The native wedge complement is an exact division-free quadratic cone. -/
theorem not_abs_wedge_iff_cost_cone
    (gamma m x y : ℝ) (hgamma : 0 < gamma) (hm : 0 < m)
    (hsquare : m ^ 2 = 1 / gamma) :
    (¬ |y| < m * |x|) ↔ 0 ≤ gamma * y ^ 2 - x ^ 2 := by
  rw [abs_wedge_iff_squared_wedge m x y hm, not_lt, hsquare]
  have hquot : (1 / gamma) * x ^ 2 = x ^ 2 / gamma := by ring
  rw [hquot, div_le_iff₀ hgamma]
  constructor <;> intro h <;> nlinarith only [h]

/-- The rational arithmetic defect used in the spectral attachment. -/
def arithmeticDefect (r : ℕ → ℕ → ℚ) (J n : ℕ) : ℚ :=
  1 - score r J n

theorem arithmeticDefect_eq_cost_fraction
    (r : ℕ → ℕ → ℚ) (J n : ℕ) (hcost : 0 < cost r J n) :
    arithmeticDefect r J n = cost r J n / (1 + cost r J n) := by
  have hden : 1 + cost r J n ≠ 0 := by linarith only [hcost]
  unfold arithmeticDefect score
  field_simp [hden] <;> ring

theorem arithmeticDefect_bounds
    (r : ℕ → ℕ → ℚ) (J n : ℕ) (hcost : 0 < cost r J n) :
    0 < arithmeticDefect r J n ∧ arithmeticDefect r J n < 1 := by
  have hs := score_bounds r J n hcost
  unfold arithmeticDefect
  constructor <;> linarith only [hs.1, hs.2]

/-- The finite budget is precisely a strict arithmetic-defect threshold. -/
theorem adjacentCheck_iff_arithmeticDefect_lt
    (r : ℕ → ℕ → ℚ) (B J n : ℕ) (hcost : 0 < cost r J n) :
    AdjacentCheck r B J n ↔ arithmeticDefect r J n < 1 / ((B : ℚ) + 1) := by
  rw [adjacentCheck_iff_cost, arithmeticDefect_eq_cost_fraction r J n hcost]
  have hgden : (0 : ℚ) < 1 + cost r J n := by linarith only [hcost]
  have hBden : (0 : ℚ) < (B : ℚ) + 1 := by positivity
  rw [div_lt_div_iff₀ hgden hBden]
  constructor <;> intro h <;> nlinarith only [h]

theorem arithmeticSlope_sq_eq_reciprocal_cost
    (r : ℕ → ℕ → ℚ) (J n : ℕ) (hcost : 0 < cost r J n) :
    arithmeticSlope r J n ^ 2 = 1 / (cost r J n : ℝ) := by
  simpa only [slopeSquared, Rat.cast_div, Rat.cast_one] using
    arithmeticSlope_sq r J n hcost

/-- Pointwise native-wedge identity at an arithmetic slope. -/
theorem arithmetic_nonwedge_iff_cost_cone
    (r : ℕ → ℕ → ℚ) (J n : ℕ) (hcost : 0 < cost r J n) (x y : ℝ) :
    (¬ |y| < arithmeticSlope r J n * |x|) ↔
      0 ≤ (cost r J n : ℝ) * y ^ 2 - x ^ 2 := by
  have hgamma : (0 : ℝ) < (cost r J n : ℝ) := by exact_mod_cast hcost
  exact not_abs_wedge_iff_cost_cone (cost r J n : ℝ)
    (arithmeticSlope r J n) x y hgamma (arithmeticSlope_pos r J n hcost)
    (arithmeticSlope_sq_eq_reciprocal_cost r J n hcost)

theorem cost_cone_iff_arithmeticDefect_bound
    (r : ℕ → ℕ → ℚ) (J n : ℕ) (hcost : 0 < cost r J n) (x y : ℝ) :
    (0 ≤ (cost r J n : ℝ) * y ^ 2 - x ^ 2) ↔
      horizontalDefect x y ≤ (arithmeticDefect r J n : ℝ) := by
  have hgamma : (0 : ℝ) < (cost r J n : ℝ) := by exact_mod_cast hcost
  have hdefect : (arithmeticDefect r J n : ℝ) =
      (cost r J n : ℝ) / (1 + (cost r J n : ℝ)) := by
    exact_mod_cast arithmeticDefect_eq_cost_fraction r J n hcost
  rw [hdefect, horizontalDefect_le_cost_fraction_iff _ _ _ hgamma]
  constructor <;> intro h <;> linarith only [h]

/-- Clearing the previous reduced denominator preserves the cone sign. -/
theorem integer_cone_iff_cost_cone
    (r : ℕ → ℕ → ℚ) (J n : ℕ) (x y : ℝ) :
    (0 ≤ (crossNumerator r J n : ℝ) * y ^ 2 - ((r J n).den : ℝ) * x ^ 2) ↔
      0 ≤ (cost r J n : ℝ) * y ^ 2 - x ^ 2 := by
  have hden : (0 : ℝ) < ((r J n).den : ℝ) := by
    exact_mod_cast (r J n).den_pos
  have hcross : (crossNumerator r J n : ℝ) =
      ((r J n).den : ℝ) * (cost r J n : ℝ) := by
    exact_mod_cast crossNumerator_cast_identity r J n
  have heq :
      (crossNumerator r J n : ℝ) * y ^ 2 - ((r J n).den : ℝ) * x ^ 2 =
        ((r J n).den : ℝ) * ((cost r J n : ℝ) * y ^ 2 - x ^ 2) := by
    rw [hcross]
    ring
  rw [heq]
  constructor
  · intro h
    by_contra hn
    have hneg : (cost r J n : ℝ) * y ^ 2 - x ^ 2 < 0 := lt_of_not_ge hn
    exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg hden hneg)
  · intro h
    exact mul_nonneg hden.le h

/-- Actual zero coordinate; the value at the central point is zero. -/
def zeroAngularDefect (rho : ℂ) : ℝ :=
  horizontalDefect (rho.re - (1 : ℝ) / 2) rho.im

def NativeZeroCostCone (gamma : ℝ) : Prop :=
  ∀ rho : ℂ, 0 < rho.re → rho.re < 1 → riemannZeta rho = 0 →
    0 ≤ gamma * rho.im ^ 2 - (rho.re - (1 : ℝ) / 2) ^ 2

def NativeZeroAngularDefectBound (d : ℝ) : Prop :=
  ∀ rho : ℂ, 0 < rho.re → rho.re < 1 → riemannZeta rho = 0 →
    zeroAngularDefect rho ≤ d

def NativeZeroIntegerCone (r : ℕ → ℕ → ℚ) (J n : ℕ) : Prop :=
  ∀ rho : ℂ, 0 < rho.re → rho.re < 1 → riemannZeta rho = 0 →
    0 ≤ (crossNumerator r J n : ℝ) * rho.im ^ 2 -
      ((r J n).den : ℝ) * (rho.re - (1 : ℝ) / 2) ^ 2

/-- Exact division-free characterization of the actual native QQRH predicate. -/
theorem NATIVE_QQRH_ARITHMETIC_SLOPE_IFF_ZERO_COST_CONE
    (r : ℕ → ℕ → ℚ) (J n : ℕ) (hcost : 0 < cost r J n) :
    LanglandsAssembly.QQRH (arithmeticSlope r J n) ↔
      NativeZeroCostCone (cost r J n : ℝ) := by
  constructor
  · intro hq rho hlo hhi hz
    apply (arithmetic_nonwedge_iff_cost_cone r J n hcost
      (rho.re - (1 : ℝ) / 2) rho.im).mp
    intro hw
    exact hq rho hlo hhi hw hz
  · intro hc rho hlo hhi hw hz
    exact ((arithmetic_nonwedge_iff_cost_cone r J n hcost
      (rho.re - (1 : ℝ) / 2) rho.im).mpr (hc rho hlo hhi hz)) hw

/-- The actual native predicate is bounded by the actual rational defect. -/
theorem NATIVE_QQRH_ARITHMETIC_SLOPE_IFF_ZERO_ANGULAR_DEFECT_BOUND
    (r : ℕ → ℕ → ℚ) (J n : ℕ) (hcost : 0 < cost r J n) :
    LanglandsAssembly.QQRH (arithmeticSlope r J n) ↔
      NativeZeroAngularDefectBound (arithmeticDefect r J n : ℝ) := by
  rw [NATIVE_QQRH_ARITHMETIC_SLOPE_IFF_ZERO_COST_CONE r J n hcost]
  constructor
  · intro hc rho hlo hhi hz
    exact (cost_cone_iff_arithmeticDefect_bound r J n hcost
      (rho.re - (1 : ℝ) / 2) rho.im).mp (hc rho hlo hhi hz)
  · intro hd rho hlo hhi hz
    exact (cost_cone_iff_arithmeticDefect_bound r J n hcost
      (rho.re - (1 : ℝ) / 2) rho.im).mpr (hd rho hlo hhi hz)

/-- The previous denominator clears the normalized cone exactly. -/
theorem NATIVE_QQRH_ARITHMETIC_SLOPE_IFF_ZERO_INTEGER_CONE
    (r : ℕ → ℕ → ℚ) (J n : ℕ) (hcost : 0 < cost r J n) :
    LanglandsAssembly.QQRH (arithmeticSlope r J n) ↔ NativeZeroIntegerCone r J n := by
  rw [NATIVE_QQRH_ARITHMETIC_SLOPE_IFF_ZERO_COST_CONE r J n hcost]
  constructor
  · intro hc rho hlo hhi hz
    exact (integer_cone_iff_cost_cone r J n
      (rho.re - (1 : ℝ) / 2) rho.im).mpr (hc rho hlo hhi hz)
  · intro hi rho hlo hhi hz
    exact (integer_cone_iff_cost_cone r J n
      (rho.re - (1 : ℝ) / 2) rho.im).mp (hi rho hlo hhi hz)

/-- This all-sample obstruction equivalence needs no admission or cofinality. -/
theorem ALL_ARITHMETIC_QQRH_IFF_ALL_ZERO_ANGULAR_DEFECT_BOUNDS
    (r : ℕ → ℕ → ℚ) (hcost : ∀ J n : ℕ, 0 < cost r J n) :
    NativeQQRHOnArithmeticSlopes r ↔
      ∀ rho : ℂ, 0 < rho.re → rho.re < 1 → riemannZeta rho = 0 →
        ∀ J n : ℕ, zeroAngularDefect rho ≤ (arithmeticDefect r J n : ℝ) := by
  constructor
  · intro hq rho hlo hhi hz J n
    exact (NATIVE_QQRH_ARITHMETIC_SLOPE_IFF_ZERO_ANGULAR_DEFECT_BOUND
      r J n (hcost J n)).mp (hq J n) rho hlo hhi hz
  · intro hd J n
    apply (NATIVE_QQRH_ARITHMETIC_SLOPE_IFF_ZERO_ANGULAR_DEFECT_BOUND
      r J n (hcost J n)).mpr
    intro rho hlo hhi hz
    exact hd rho hlo hhi hz J n

theorem ALL_ARITHMETIC_QQRH_IFF_ALL_ZERO_INTEGER_CONES
    (r : ℕ → ℕ → ℚ) (hcost : ∀ J n : ℕ, 0 < cost r J n) :
    NativeQQRHOnArithmeticSlopes r ↔ ∀ J n : ℕ, NativeZeroIntegerCone r J n := by
  constructor
  · intro hq J n
    exact (NATIVE_QQRH_ARITHMETIC_SLOPE_IFF_ZERO_INTEGER_CONE
      r J n (hcost J n)).mp (hq J n)
  · intro hi J n
    exact (NATIVE_QQRH_ARITHMETIC_SLOPE_IFF_ZERO_INTEGER_CONE
      r J n (hcost J n)).mpr (hi J n)

/-- A joint finite certificate gives a quantitative bound for each actual zero. -/
theorem zeroAngularDefect_lt_budget_of_joint_certificate
    (r : ℕ → ℕ → ℚ) (B J n : ℕ) (hcost : 0 < cost r J n)
    (hc : AdjacentCheck r B J n)
    (hq : LanglandsAssembly.QQRH (arithmeticSlope r J n))
    (rho : ℂ) (hlo : 0 < rho.re) (hhi : rho.re < 1) (hz : riemannZeta rho = 0) :
    zeroAngularDefect rho < 1 / ((B : ℝ) + 1) := by
  have hd := (NATIVE_QQRH_ARITHMETIC_SLOPE_IFF_ZERO_ANGULAR_DEFECT_BOUND
    r J n hcost).mp hq rho hlo hhi hz
  have hsmallQ := (adjacentCheck_iff_arithmeticDefect_lt r B J n hcost).mp hc
  have hsmallR : (arithmeticDefect r J n : ℝ) < 1 / ((B : ℝ) + 1) := by
    have hcast : (arithmeticDefect r J n : ℝ) <
        ((1 / ((B : ℚ) + 1) : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hsmallQ
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast] using hcast
  exact hd.trans_lt hsmallR

end AttackOnZeta.UniformAdjacentQQRHObstruction
