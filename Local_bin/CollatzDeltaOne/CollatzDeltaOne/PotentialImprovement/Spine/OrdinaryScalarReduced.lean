import CollatzDeltaOne.PotentialImprovement.Spine.Directed

namespace CollatzDeltaOne.PotentialImprovement

def ordinaryReducedN : ℕ :=
  6*363105920000000000000000000*4929515123799^3*
    4517973850326^2*3^531

def ordinaryReducedD : ℕ :=
  10^60*2^38784*916290731874155065183529

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 200000 in
theorem ordinaryReducedCheck :
    34379266*ordinaryReducedD < ordinaryReducedN*5^16342 := by decide

theorem ordinaryReducedLift :
    34379266*(10^60*2^(841+54285)*916290731874155065183529) <
      ordinaryReducedN*10^16342 := by
  have h := Nat.mul_lt_mul_of_pos_right ordinaryReducedCheck
    (show 0 < (2 : ℕ)^16342 by positivity)
  have he : (841+54285 : ℕ) = 38784+16342 := by decide
  rw [he, pow_add]
  have hten : (10 : ℕ)^16342 = 5^16342*2^16342 := by
    rw [← mul_pow]
  rw [hten]
  unfold ordinaryReducedD at h
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

end CollatzDeltaOne.PotentialImprovement
