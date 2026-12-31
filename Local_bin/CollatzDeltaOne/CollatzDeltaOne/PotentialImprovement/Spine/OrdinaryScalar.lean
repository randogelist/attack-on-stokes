import CollatzDeltaOne.PotentialImprovement.Spine.Directed

namespace CollatzDeltaOne.PotentialImprovement

def ordinaryNumerator : ℕ :=
  6*363105920000000000000000000*4929515123799^3*
    4517973850326^2*3^531

def ordinaryDenominator : ℕ :=
  10^60*2^(841+54285)*916290731874155065183529

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem ordinaryScalarInteger :
    34379266*ordinaryDenominator <
      ordinaryNumerator*10^16342 := by decide

theorem ordinaryScalarReal :
    (34379266 : ℝ)/10^16342 <
      (ordinaryNumerator : ℝ)/ordinaryDenominator := by
  have hd : 0 < ordinaryDenominator := by
    unfold ordinaryDenominator
    positivity
  have hd' : (0 : ℝ) < ordinaryDenominator := by exact_mod_cast hd
  have ht : (0 : ℝ) < 10^16342 := by positivity
  have h : (34379266 : ℝ)*(ordinaryDenominator : ℝ) <
      (ordinaryNumerator : ℝ)*10^16342 := by
    exact_mod_cast ordinaryScalarInteger
  apply (div_lt_iff₀ hd').2
  rw [div_mul_eq_mul_div]
  exact (div_lt_iff₀ ht).2 h

theorem ordinaryTransfer (mass delta C L : ℝ)
    (hL : 0 < L) (hl : C ≤ mass)
    (hu : mass ≤ delta*L/2) :
    2*C/L ≤ delta := by
  apply (div_le_iff₀ hL).2
  linarith

end CollatzDeltaOne.PotentialImprovement
