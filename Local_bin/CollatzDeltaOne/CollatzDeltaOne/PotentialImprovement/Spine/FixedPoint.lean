import CollatzDeltaOne.PotentialImprovement.Spine.Directed

namespace CollatzDeltaOne.PotentialImprovement

def mulDown (P a b : ℕ) : ℕ := a*b/P
def mulUp (P a b : ℕ) : ℕ := (a*b+P-1)/P

theorem mulDown_sound (P a b : ℕ) (hP : 0 < P) :
    (mulDown P a b : ℝ)/P ≤ ((a : ℝ)/P)*((b : ℝ)/P) := by
  have hp : (0 : ℝ) < P := by exact_mod_cast hP
  have h := natDivLower (a*b) P hP
  unfold mulDown
  push_cast at h
  calc
    _ ≤ ((a : ℝ)*b/P)/P := div_le_div_of_nonneg_right h hp.le
    _ = _ := by field_simp <;> ring

theorem ceilMul (n P : ℕ) (hP : 0 < P) :
    n ≤ ((n+P-1)/P)*P := by
  have h := Nat.mod_add_div (n+P-1) P
  have hm := Nat.mod_lt (n+P-1) hP
  rw [Nat.mul_comm P ((n+P-1)/P)] at h
  omega

theorem mulUp_sound (P a b : ℕ) (hP : 0 < P) :
    ((a : ℝ)/P)*((b : ℝ)/P) ≤ (mulUp P a b : ℝ)/P := by
  have hp : (0 : ℝ) < P := by exact_mod_cast hP
  have hn := ceilMul (a*b) P hP
  have hr : (a : ℝ)*b ≤ (mulUp P a b : ℝ)*P := by
    exact_mod_cast hn
  calc
    _ = ((a : ℝ)*b/P)/P := by field_simp <;> ring
    _ ≤ ((mulUp P a b : ℝ)*P/P)/P :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hr hp.le) hp.le
    _ = _ := by field_simp

end CollatzDeltaOne.PotentialImprovement
