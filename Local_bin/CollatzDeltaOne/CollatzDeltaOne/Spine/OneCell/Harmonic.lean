import CollatzDeltaOne.Spine.OneCell.LogBracket

/-! Integer accumulation of the upper approximation to log(4/3).
The initial pair represents 1/m. Each step adds one reciprocal. -/
namespace CollatzDeltaOne.OneCell
open Finset
set_option autoImplicit false

def upperPair (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,m)
  | j+1 =>
    let p := upperPair m j
    let d := 3*m+j+1
    (p.1*d+p.2, p.2*d)

def upperNum (m : ℕ) : ℕ := (upperPair m m).1
def upperDen (m : ℕ) : ℕ := (upperPair m m).2

private theorem add_recip (a b d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    (a:ℚ) / (b:ℚ) + 1 / (d:ℚ) = ((↑(a*d+b) : ℚ) / (↑(b*d) : ℚ)) := by
  have hb' : (0:ℚ) < b := Nat.cast_pos.mpr hb
  have hd' : (0:ℚ) < d := Nat.cast_pos.mpr hd
  simp only [Nat.cast_add,Nat.cast_mul]
  field_simp <;> ring

private theorem upperPair_spec {m : ℕ} (hm : 0 < m) (j : ℕ) :
    0 < (upperPair m j).2 ∧
    (∑ i ∈ range j, 1 / (3 * (m:ℚ) + (i:ℚ) + 1)) + 1 / (m:ℚ) =
      ((upperPair m j).1 : ℚ) / ((upperPair m j).2 : ℚ) := by
  induction j with
  | zero => simp [upperPair,hm]
  | succ j ih =>
    let d := 3*m+j+1
    have hd : 0 < d := Nat.succ_pos _
    have hc : (d:ℚ) = 3 * (m:ℚ) + (j:ℚ) + 1 := by simp [d]
    refine ⟨Nat.mul_pos ih.1 hd,?_⟩
    rw [sum_range_succ,add_right_comm _ _ (1 / (m:ℚ)),ih.2,← hc]
    exact add_recip (upperPair m j).1 (upperPair m j).2 d ih.1 hd

theorem upperDen_pos {m : ℕ} (hm : 0 < m) : 0 < upperDen m :=
  (upperPair_spec hm m).1

theorem upper_eq {m : ℕ} (hm : 0 < m) :
    logFloor m + 1 / (m:ℚ) = (upperNum m : ℚ) / (upperDen m : ℚ) :=
  (upperPair_spec hm m).2

/-- After j terms the current numerator covers j times the
denominator at scale 4m. Only natural-number operations occur. -/
private theorem pair_quarter (m j : ℕ) (hj : j ≤ m) :
    j * (upperPair m j).2 ≤ (4*m) * (upperPair m j).1 := by
  induction j with
  | zero => rw [zero_mul]; exact Nat.zero_le _
  | succ j ih =>
    let p := upperPair m j
    let d := 3*m+j+1
    have hd : d ≤ 4*m := by unfold d; omega
    have prev : j * p.2 ≤ (4*m)*p.1 := ih (Nat.le_of_succ_le hj)
    change (j+1) * (p.2*d) ≤ (4*m) * (p.1*d + p.2)
    calc
      _ = (j*p.2)*d + p.2*d := by rw [Nat.succ_mul, mul_assoc]
      _ ≤ ((4*m)*p.1)*d + p.2*(4*m) :=
        Nat.add_le_add (Nat.mul_le_mul_right d prev) (Nat.mul_le_mul_left p.2 hd)
      _ = _ := by
        rw [mul_add (4*m) (p.1*d) p.2, mul_assoc (4*m) p.1 d, mul_comm p.2 (4*m)]

theorem upper_quarter {m : ℕ} (hm : 0 < m) : upperDen m ≤ 4 * upperNum m := by
  apply le_of_mul_le_mul_left _ hm
  rw [← mul_assoc, mul_comm m 4]
  exact pair_quarter m m le_rfl

end CollatzDeltaOne.OneCell
