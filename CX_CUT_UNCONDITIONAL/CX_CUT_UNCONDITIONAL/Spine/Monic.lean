import CX_CUT_UNCONDITIONAL.Spine.LogBounds
import CX_CUT_UNCONDITIONAL.Spine.Registry
import CX_CUT_UNCONDITIONAL.Spine.SmallOrders

set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicDivisor CubicMoment

def MonicBelow100 : Prop :=
  ∀ xs : List ℤ, xs ≠ [] → ∀ k : ℕ, 1 ≤ k → k < 100 →
    |moment (oneCut (filtered xs)) k| < 256 * (polyCost xs : ℝ) * (k : ℝ)^3

theorem monicBelow100_of_estimate
    (est : ∀ xs : List ℤ, xs ≠ [] → ∀ k : ℕ, 1 ≤ k → k < 100 →
      |moment (oneCut (filtered xs)) k| ≤
        386 * (xs.length : ℝ) * (7 / 6 : ℝ)^k) : MonicBelow100 :=
  fun xs hx k lo hi => monic_small_of_estimate xs hx k lo hi (est xs hx k lo hi)

private theorem monic_factor (allK : MonicBoundTarget)
    (xs : List ℤ) (hx : xs ≠ []) (k : ℕ) (hk : 100 ≤ k)
    (A : ℝ) (ha : logFactor (k : ℝ) ≤ A) :
    |moment (oneCut (filtered xs)) k| ≤ A * (xs.length : ℝ) * (7/6 : ℝ)^k := by
  calc
    _ ≤ (xs.length : ℝ) * (7/6 : ℝ)^k * logFactor (k : ℝ) := allK xs hx k hk
    _ ≤ (xs.length : ℝ) * (7/6 : ℝ)^k * A :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ = _ := by ring

theorem monic_from_small_and_E07 (small : MonicBelow100) (allK : MonicBoundTarget) :
    MonicTarget := by
  intro xs hx k lo hi
  by_cases hk : k < 100
  · exact small xs hx k lo hk
  · have hl : 100 ≤ k := by omega
    apply monic_medium_of_estimate xs hx k hl hi
    exact monic_factor allK xs hx k hl _ (logFactor_130 (k : ℝ)
      (by exact_mod_cast hl) (by exact_mod_cast hi))

theorem cubic_from_E03_E07 (monic : MonicTarget) (allK : MonicBoundTarget) :
    CubicTarget := by
  intro k lo hi
  by_cases hk : k ≤ 130
  · exact monic [-2,0,0] (by simp) k lo hk
  · have hl : 100 ≤ k := by omega
    change _ < 256 * (polyCost [-2, 0, 0] : ℝ) * (k : ℝ)^3
    rw [cubic_cost_real]
    apply cubic_large_of_estimate k (by omega) hi
    have e := monic_factor allK [-2,0,0] (by simp) k hl 14
      (logFactor_144 (k : ℝ) (by exact_mod_cast hl) (by exact_mod_cast hi))
    rw [show (([-2, 0, 0] : List ℤ).length : ℝ) = 3 by norm_num] at e
    exact e

end CutConstruction
end
