import MasterPackage.Challengers

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineSingularSeriesLocalFactorStage2AV34

/-!
# V34 Bernoulli bounds for affine local factors — UNCOMPILED

This micro-rib contains only the two real-variable power inequalities used by
the large-prime singular-factor estimates.  It has no affine root-count,
Euler-product, V32, or V33 dependency.

No native work-pass, certification, database-admission, or binary-publication
claim is attached.
-/

/-- Bernoulli lower bound for the local denominator. -/
theorem one_sub_pow_ge_linear
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * t ≤ (1 - t) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    calc
      _ ≤ (1 - (k : ℝ) * t) * (1 - t) := by
        have h : 0 ≤ (k : ℝ) * t ^ 2 := by positivity
        nlinarith only [h]
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ht1)

/-- Quadratic upper bound for the same denominator. -/
theorem one_sub_pow_le_quadratic
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    (1 - t) ^ k ≤
      1 - (k : ℝ) * t + (k : ℝ) ^ 2 * t ^ 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    calc
      _ ≤ (1 - (k : ℝ) * t + (k : ℝ) ^ 2 * t ^ 2) * (1 - t) :=
        mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ht1)
      _ = 1 - ((k : ℝ) + 1) * t + ((k : ℝ) + 1) ^ 2 * t ^ 2 -
          ((k : ℝ) + 1) * t ^ 2 - (k : ℝ) ^ 2 * t ^ 3 := by ring
      _ ≤ _ := by
        have h1 : 0 ≤ ((k : ℝ) + 1) * t ^ 2 := by positivity
        have h2 : 0 ≤ (k : ℝ) ^ 2 * t ^ 3 := by positivity
        linarith

#print axioms MasterPackage.AffineSingularSeriesLocalFactorStage2AV34.one_sub_pow_ge_linear
#print axioms MasterPackage.AffineSingularSeriesLocalFactorStage2AV34.one_sub_pow_le_quadratic

end MasterPackage.AffineSingularSeriesLocalFactorStage2AV34
