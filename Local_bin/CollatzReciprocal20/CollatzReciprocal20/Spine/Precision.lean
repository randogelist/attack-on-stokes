import CollatzReciprocal20.Spine.Histogram

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20

private theorem le_two_pow (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < (2:ℕ)^n := by positivity
    rw [pow_succ]
    omega

private theorem depth_exact {j : ℕ} (hj : 2 ≤ j) :
    depth j = 2^(j-2) := by
  unfold depth
  have he : (2:ℕ)^j = 2^(j-2) * 4 := by
    calc
      _ = 2 ^ (j-2+2) := by rw [Nat.sub_add_cancel hj]
      _ = _ := by rw [pow_add] <;> rfl
  rw [he, Nat.mul_div_cancel _ (by decide : 0 < 4)]

theorem histogram_of_fixed (h : FixedLengthMixing) : HistogramBound := by
  obtain ⟨C,T,hCT⟩ := h
  refine ⟨C+T+200022, ?_⟩
  intro j hj
  have he := depth_exact (show 2 ≤ j by omega)
  have ht : T ≤ depth j := by
    rw [he]
    exact (le_two_pow T).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs : precision j * 2^C ≤ depth j ^ 100011 := by
    unfold precision
    rw [he, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hb : precision j * discrepancy (depth j) * 2^C ≤ 2 ^ depth j * 2^C := by
    calc
      _ = (precision j * 2^C) * discrepancy (depth j) := by ring
      _ ≤ depth j ^ 100011 * discrepancy (depth j) := Nat.mul_le_mul_right _ hs
      _ ≤ C * 2 ^ depth j := hCT _ ht
      _ ≤ 2^C * 2 ^ depth j := Nat.mul_le_mul_right _ (le_two_pow C)
      _ = _ := mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hb (by positivity)

end CollatzRS20
