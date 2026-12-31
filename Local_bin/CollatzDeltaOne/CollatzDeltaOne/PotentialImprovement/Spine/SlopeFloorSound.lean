import CollatzDeltaOne.PotentialImprovement.Spine.RetainedFloorSound

namespace CollatzDeltaOne.PotentialImprovement

theorem slopeFloorScale (P fl W K uh : ℕ)
    (hp : 0 < P) (hk : 0 < K) (hu : 0 < uh) :
    (((512*1087417292*fl*W*1000000/(10^10*33*K*uh) : ℕ) : ℝ)/P) ≤
      (512 : ℝ)*(1087417292/10^10)*((fl : ℝ)/P)*
      ((W : ℝ)/P)/(33*((K : ℝ)/1000000)*((uh : ℝ)/P)) := by
  have h := natDivLower (512*1087417292*fl*W*1000000)
    (10^10*33*K*uh) (by positivity)
  have hp' : (0 : ℝ) < P := by exact_mod_cast hp
  have hk' : (0 : ℝ) < K := by exact_mod_cast hk
  have hu' : (0 : ℝ) < uh := by exact_mod_cast hu
  have hh := div_le_div_of_nonneg_right h hp'.le
  push_cast at hh
  calc
    _ ≤ _ := hh
    _ = _ := by field_simp <;> ring

end CollatzDeltaOne.PotentialImprovement
