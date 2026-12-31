import CollatzDeltaOne.PotentialImprovement.Spine.Directed

namespace CollatzDeltaOne.PotentialImprovement

def scaledFloor (P n d : ℕ) : ℕ := P * n / d

theorem scaledFloor_sound (P n d : ℕ) (hP : 0 < P) (hd : 0 < d) :
    (scaledFloor P n d : ℝ) / P ≤ (n : ℝ) / d := by
  have hp : (0 : ℝ) < P := by exact_mod_cast hP
  have h := natDivLower (P * n) d hd
  unfold scaledFloor
  apply (div_le_iff₀ hp).2
  push_cast at h
  calc
    _ ≤ (P : ℝ) * n / d := h
    _ = (n : ℝ) / d * P := by ring

def directedWidth (a b : ℕ) : ℕ := a - b - 1

theorem directedWidth_sound (P a b : ℕ) (U V : ℝ)
    (hP : 0 < P) (hUV : V ≤ U)
    (ha : (a : ℝ) ≤ (P : ℝ) * U)
    (hb : (P : ℝ) * V ≤ (b : ℝ) + 1) :
    (directedWidth a b : ℝ) / P ≤ U - V := by
  have hp : (0 : ℝ) < P := by exact_mod_cast hP
  apply (div_le_iff₀ hp).2
  unfold directedWidth
  by_cases h : b + 1 ≤ a
  · have he : a - b - 1 + (b + 1) = a := by omega
    have heR : ((a - b - 1 : ℕ) : ℝ) + ((b : ℝ) + 1) = a := by
      exact_mod_cast he
    nlinarith
  · have hz : a - b - 1 = 0 := by omega
    rw [hz, Nat.cast_zero]
    exact mul_nonneg (sub_nonneg.mpr hUV) hp.le

end CollatzDeltaOne.PotentialImprovement
