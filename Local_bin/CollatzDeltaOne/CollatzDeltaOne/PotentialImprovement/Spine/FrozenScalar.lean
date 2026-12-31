import CollatzDeltaOne.PotentialImprovement.Spine.Directed

namespace CollatzDeltaOne.PotentialImprovement

def frozenNumerator : ℕ :=
  12*363105920000000000000000000*4929515123799^3*
    4517973850326^2*3^531

def frozenDenominator : ℕ :=
  10^60*2^(841+54285)*916290731874155065183529

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem frozenScalarInteger :
    68758531*frozenDenominator < frozenNumerator*10^16342 := by decide

theorem frozenScalarReal :
    (68758531 : ℝ)/10^16342 <
      (frozenNumerator : ℝ)/frozenDenominator := by
  have hd : 0 < frozenDenominator := by
    unfold frozenDenominator
    positivity
  have hd' : (0 : ℝ) < frozenDenominator := by exact_mod_cast hd
  have ht : (0 : ℝ) < 10^16342 := by positivity
  have h : (68758531 : ℝ)*(frozenDenominator : ℝ) <
      (frozenNumerator : ℝ)*10^16342 := by
    exact_mod_cast frozenScalarInteger
  apply (div_lt_iff₀ hd').2
  rw [div_mul_eq_mul_div]
  exact (div_lt_iff₀ ht).2 h

end CollatzDeltaOne.PotentialImprovement
