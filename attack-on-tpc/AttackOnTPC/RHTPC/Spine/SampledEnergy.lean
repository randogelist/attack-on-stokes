import AttackOnTPC.RHTPC.Spine.RankTransform

/-!
# Negative energy of the sampled discrepancy

The rank inequality controls the negative part of U. An error at most
K m per sample adds at most 2 K² X³ to twice its cumulative energy.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

def negativeEnergy (X : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 2 X, (max 0 (-U m))^2

theorem negativeEnergy_le (X : ℕ) : negativeEnergy X ≤ B X := by
  unfold negativeEnergy B
  refine Finset.sum_le_sum fun m _ => ?_
  exact pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max le_rfl (neg_le_neg (D_le_U m))) 2

theorem sample_error (E : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hcomp : ∀ n : ℕ, 2 ≤ n → |E n - U n| ≤ K * (n : ℝ)) (X : ℕ) :
    (∑ m ∈ Finset.Icc 2 X, (max 0 (-E m))^2) ≤
      2 * negativeEnergy X + 2 * K^2 * (X : ℝ)^3 := by
  have hcard : ((Finset.Icc 2 X).card : ℝ) ≤ (X : ℝ) := by
    rw [Nat.card_Icc]
    exact Nat.cast_le.mpr (by omega)
  calc
    _ ≤ ∑ m ∈ Finset.Icc 2 X,
          (2 * (max 0 (-U m))^2 + 2 * K^2 * (X : ℝ)^2) := by
      refine Finset.sum_le_sum fun m hm => ?_
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
      have herr : |E m - U m| ≤ K * (X : ℝ) :=
        (hcomp m hl).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) hK)
      have hmax : max 0 (-E m) ≤ max 0 (-U m) + K * (X : ℝ) := by
        apply max_le
        · exact add_nonneg (le_max_left _ _) (mul_nonneg hK (Nat.cast_nonneg X))
        · linarith only [(abs_le.mp herr).1, le_max_right (0 : ℝ) (-U m)]
      refine (pow_le_pow_left₀ (le_max_left _ _) hmax 2).trans ?_
      nlinarith only [sq_nonneg (max 0 (-U m) - K * (X : ℝ))]
    _ = 2 * negativeEnergy X +
          ((Finset.Icc 2 X).card : ℝ) * (2 * K^2 * (X : ℝ)^2) := by
      unfold negativeEnergy
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * negativeEnergy X + (X : ℝ) * (2 * K^2 * (X : ℝ)^2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = 2 * negativeEnergy X + 2 * K^2 * (X : ℝ)^3 := by ring

end AttackOnTPC.RHTPC
