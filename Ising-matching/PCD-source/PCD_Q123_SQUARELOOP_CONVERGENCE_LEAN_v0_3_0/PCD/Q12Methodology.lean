import PCD.Q12Defs

namespace PCD

noncomputable section

/-- The rational transmission coordinate agrees with v/(q+v) on this seed. -/
theorem q12_t_coordinate (d q : Nat) (hd2 : 2 ≤ d) (hq1 : 1 ≤ q) :
    vB12 d q / ((q : ℝ) + vB12 d q) = tB12 d := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hqR : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (show 0 < q by omega)
  have hm : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hs : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
  have hsum : (0 : ℝ) < (q : ℝ) + (q : ℝ) / (2 * ((d : ℝ) - 1)) := by
    positivity
  unfold vB12 tB12
  rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  field_simp [ne_of_gt hm, ne_of_gt hs, ne_of_gt hqR, ne_of_gt hsum]
  ring

/-- The factor three is exactly the normalization by the dimension-two seed. -/
theorem q12_t_ratio (d : Nat) :
    tRatio12 d = tB12 d / tB12 2 := by
  norm_num [tRatio12, tB12]
  ring

/-- The dimension-two square-loop exponent is exactly its planar input. -/
theorem q12_delta_at_planar (q : Nat) :
    deltaSquare12 2 q = deltaPlanar12 q := by
  norm_num [deltaSquare12, tRatio12]

/-- The q=1 planar input is the logarithmic odds correction from the seed. -/
theorem q12_planar_calibration_one :
    deltaPlanar12 1 = Real.log (Real.sqrt 1 / vB12 2 1) := by
  norm_num [deltaPlanar12, vB12]

/-- The q=2 planar input is the logarithmic odds correction from the seed. -/
theorem q12_planar_calibration_two :
    deltaPlanar12 2 = Real.log (Real.sqrt 2 / vB12 2 2) := by
  norm_num [deltaPlanar12, vB12]
  exact (Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm

/-- The calibrated q=1 activity is the exact planar activity one. -/
theorem q12_planar_activity_one : vSquare12 2 1 = 1 := by
  rw [vSquare12, q12_delta_at_planar]
  have he : Real.exp (Real.log (2 : ℝ)) = 2 := Real.exp_log (by norm_num)
  norm_num [vB12, deltaPlanar12, he]

/-- The calibrated q=2 activity is the exact planar activity sqrt(2). -/
theorem q12_planar_activity_two : vSquare12 2 2 = Real.sqrt 2 := by
  rw [vSquare12, q12_delta_at_planar]
  have he : Real.exp (Real.log (2 : ℝ) / 2) = Real.sqrt 2 := by
    rw [Real.exp_half, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num [vB12, deltaPlanar12, he]

/-- The q=1 square-lattice anchor is preserved exactly. -/
theorem q12_planar_anchor_one : pSquare12 2 1 = (1 : ℝ) / 2 := by
  rw [pSquare12, q12_planar_activity_one]
  norm_num

/-- The q=2 square-lattice anchor is preserved exactly. -/
theorem q12_planar_anchor_two :
    pSquare12 2 2 = Real.sqrt 2 / (1 + Real.sqrt 2) := by
  rw [pSquare12, q12_planar_activity_two]

/-- The two planar calibrations induce an exact factor-two exponent relation. -/
theorem q12_delta_one_eq_two_mul_delta_two (d : Nat) :
    deltaSquare12 d 1 = 2 * deltaSquare12 d 2 := by
  norm_num [deltaSquare12, deltaPlanar12]
  ring

/-- Exact power form of the corrected activity, using the rational exponent. -/
theorem q12_activity_power_form (d q : Nat) :
    vSquare12 d q = vB12 d q * (2 : ℝ) ^
      ((((d - 1 : Nat) : ℝ) * (tRatio12 d) ^ 4) / (q : ℝ)) := by
  unfold vSquare12
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  congr 1
  unfold deltaSquare12 deltaPlanar12
  ring

/-- Exact closed power form in the same FK probability coordinate. -/
theorem q12_probability_power_form (d q : Nat) :
    pSquare12 d q =
      (vB12 d q * (2 : ℝ) ^
        ((((d - 1 : Nat) : ℝ) * (tRatio12 d) ^ 4) / (q : ℝ))) /
      (1 + vB12 d q * (2 : ℝ) ^
        ((((d - 1 : Nat) : ℝ) * (tRatio12 d) ^ 4) / (q : ℝ))) := by
  rw [pSquare12, q12_activity_power_form]

end
end PCD
