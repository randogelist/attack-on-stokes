import CollatzDeltaOne.PotentialImprovement.Spine.FixedPowerUpper

namespace CollatzDeltaOne.PotentialImprovement

def ratioDown (P n d : ℕ) : ℕ := P*n/d
def ratioUp (P n d : ℕ) : ℕ := (P*n+d-1)/d

def productDown (P : ℕ) (rows : List (ℕ × ℕ)) : ℕ :=
  rows.foldl (fun a r => mulDown P a (ratioDown P r.1 r.2)) P

def productUp (P : ℕ) (rows : List (ℕ × ℕ)) : ℕ :=
  rows.foldl (fun a r => mulUp P a (ratioUp P r.1 r.2)) P

theorem ratioDown_sound (P n d : ℕ) (hP : 0 < P) (hd : 0 < d) :
    (ratioDown P n d : ℝ)/P ≤ (n : ℝ)/d := by
  have hp : (0 : ℝ) < P := by exact_mod_cast hP
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : ratioDown P n d * d ≤ P*n := Nat.div_mul_le_self _ _
  have hr : (ratioDown P n d : ℝ)*d ≤ (P : ℝ)*n := by exact_mod_cast h
  apply (div_le_iff₀ hp).2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hd').2
  simpa [mul_comm] using hr

theorem ratioUp_sound (P n d : ℕ) (hP : 0 < P) (hd : 0 < d) :
    (n : ℝ)/d ≤ (ratioUp P n d : ℝ)/P := by
  have hp : (0 : ℝ) < P := by exact_mod_cast hP
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : P*n ≤ ratioUp P n d*d := ceilMul (P*n) d hd
  have hr : (P : ℝ)*n ≤ (ratioUp P n d : ℝ)*d := by exact_mod_cast h
  apply (div_le_iff₀ hd').2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hp).2
  simpa [mul_comm] using hr

end CollatzDeltaOne.PotentialImprovement
