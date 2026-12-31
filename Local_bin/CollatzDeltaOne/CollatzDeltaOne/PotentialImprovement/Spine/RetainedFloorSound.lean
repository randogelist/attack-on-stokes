import CollatzDeltaOne.PotentialImprovement.Spine.BracketConstants

namespace CollatzDeltaOne.PotentialImprovement

theorem retainedFloorScale (P S : ℕ) (hp : 0 < P) :
    (((2^18*S/(10^10*512*P) : ℕ) : ℝ)/P) ≤
      (2^18 : ℝ)*(S : ℝ)/(10^10*512*(P : ℝ)^2) := by
  have h := natDivLower (2^18*S) (10^10*512*P) (by positivity)
  have hp' : (0 : ℝ) < P := by exact_mod_cast hp
  have hh := div_le_div_of_nonneg_right h hp'.le
  push_cast at hh
  calc
    _ ≤ ((2^18 : ℝ)*(S : ℝ)/(10^10*512*(P : ℝ)))/P := by norm_num at hh ⊢; exact hh
    _ = _ := by field_simp <;> ring

theorem weightedBracketLower (w x W X : ℝ)
    (hw : 0 ≤ w) (hx : 0 ≤ x)
    (hW : w ≤ W) (hX : x ≤ X) :
    w*x ≤ W*X :=
  mul_le_mul hW hX hx (hw.trans hW)

end CollatzDeltaOne.PotentialImprovement
