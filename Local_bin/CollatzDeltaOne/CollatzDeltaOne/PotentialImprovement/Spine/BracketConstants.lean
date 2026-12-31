import CollatzDeltaOne.PotentialImprovement.Spine.BracketScale

namespace CollatzDeltaOne.PotentialImprovement

theorem bracketConstants (P b f : ℕ) (hp : 0 < P) :
    ((342*512*10000*b-1087417292*f : ℕ) : ℝ) /
      (10^10*512*(P : ℝ)) =
    max 0 ((342 : ℝ)/10^6*((b : ℝ)/P) -
      ((1087417292 : ℝ)/10^10)/512*((f : ℝ)/P)) := by
  have h := scaledPositivePart (342*512*10000*b) (1087417292*f)
    (10^10*512*P) (by positivity)
  push_cast at h
  have hp' : (P : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  convert h using 1 <;> congr 1 <;> field_simp [hp'] <;> ring

end CollatzDeltaOne.PotentialImprovement
