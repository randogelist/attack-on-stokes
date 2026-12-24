import PCD.Q3BaseBounds

namespace PCD

noncomputable section

/-- Coarse root bounds sufficient for a uniform Taylor remainder on the grid. -/
theorem q3_root_coarse_bounds (d : Nat) (hd3 : 3 ≤ d) (hd11 : d ≤ 11) :
    1 < root2 d ∧ root2 d < (13 : ℝ) / 10 := by
  rcases root2_d3_bounds with ⟨h3L, h3U⟩
  rcases root2_d4_bounds with ⟨h4L, h4U⟩
  rcases root2_d5_bounds with ⟨h5L, h5U⟩
  rcases root2_d6_bounds with ⟨h6L, h6U⟩
  rcases root2_d7_bounds with ⟨h7L, h7U⟩
  rcases root2_d8_bounds with ⟨h8L, h8U⟩
  rcases root2_d9_bounds with ⟨h9L, h9U⟩
  rcases root2_d10_bounds with ⟨h10L, h10U⟩
  rcases root2_d11_bounds with ⟨h11L, h11U⟩
  norm_num [rat] at h3L h3U
  norm_num [rat] at h4L h4U
  norm_num [rat] at h5L h5U
  norm_num [rat] at h6L h6U
  norm_num [rat] at h7L h7U
  norm_num [rat] at h8L h8U
  norm_num [rat] at h9L h9U
  norm_num [rat] at h10L h10U
  norm_num [rat] at h11L h11U
  interval_cases d <;> constructor <;> linarith

/-- The Bethe-like variable is positive and below one throughout d=3,...,11. -/
theorem q3_vB_bounds (d : Nat) (hd3 : 3 ≤ d) (hd11 : d ≤ 11) :
    0 < vB d ∧ vB d < 1 := by
  rcases q3_root_coarse_bounds d hd3 hd11 with ⟨hxL, hxU⟩
  have hden : 0 < (2 : ℝ) - root2 d := by linarith
  constructor
  · unfold vB
    exact div_pos (by linarith) hden
  · unfold vB
    rw [div_lt_iff₀ hden]
    linarith

/-- Uniform positive bounds for the auxiliary t-variable. -/
theorem q3_tB_coarse_bounds (d : Nat) (hd3 : 3 ≤ d) (hd11 : d ≤ 11) :
    0 < tB d ∧ tB d < (2 : ℝ) / 9 := by
  rcases q3_root_coarse_bounds d hd3 hd11 with ⟨hxL, hxU⟩
  have hden : 0 < (4 : ℝ) - root2 d := by linarith
  constructor
  · unfold tB
    exact div_pos (by linarith) hden
  · unfold tB
    rw [div_lt_iff₀ hden]
    linarith

/-- The dimension-two anchor gives a uniform ratio strictly below 3/4. -/
theorem q3_tRatio_coarse_bounds (d : Nat) (hd3 : 3 ≤ d) (hd11 : d ≤ 11) :
    0 < tRatio d ∧ tRatio d < (3 : ℝ) / 4 := by
  rcases q3_tB_coarse_bounds d hd3 hd11 with ⟨htL, htU⟩
  have ht2L := tB2_bounds.1
  norm_num [rat] at ht2L
  have ht2pos : 0 < tB 2 := by linarith
  constructor
  · unfold tRatio
    exact div_pos htL ht2pos
  · unfold tRatio
    rw [div_lt_iff₀ ht2pos]
    linarith

/-- The square-loop exponent belongs to the domain of the uniform exp bound. -/
theorem q3_deltaSquare_bounds (d : Nat) (hd3 : 3 ≤ d) (hd11 : d ≤ 11) :
    0 ≤ deltaSquare d ∧ deltaSquare d ≤ 1 := by
  rcases q3_tRatio_coarse_bounds d hd3 hd11 with ⟨hrL, hrU⟩
  rcases log_three_halves_bounds with ⟨hlogL, hlogU⟩
  norm_num [rat] at hlogL hlogU
  have hlogpos : 0 < Real.log ((3 : ℝ) / 2) := by linarith
  have hloghalf : Real.log ((3 : ℝ) / 2) ≤ (1 : ℝ) / 2 := by linarith
  have hdsub : d - 1 ≤ 10 := by omega
  have hdsubR : ((d - 1 : Nat) : ℝ) ≤ 10 := by exact_mod_cast hdsub
  have hcL : 0 ≤ ((d - 1 : Nat) : ℝ) / 2 := by positivity
  have hcU : ((d - 1 : Nat) : ℝ) / 2 ≤ 5 := by linarith
  have hr4L : 0 ≤ (tRatio d) ^ 4 := pow_nonneg (le_of_lt hrL) 4
  have hr4U : (tRatio d) ^ 4 < ((3 : ℝ) / 4) ^ 4 := by
    exact pow_lt_pow_left₀ hrU (le_of_lt hrL) (by norm_num)
  have hcoefU :
      (((d - 1 : Nat) : ℝ) / 2) * Real.log ((3 : ℝ) / 2) ≤ (5 : ℝ) / 2 := by
    calc
      (((d - 1 : Nat) : ℝ) / 2) * Real.log ((3 : ℝ) / 2)
          ≤ 5 * Real.log ((3 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hcU (le_of_lt hlogpos)
      _ ≤ 5 * ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hloghalf (by norm_num)
      _ = (5 : ℝ) / 2 := by norm_num
  constructor
  · unfold deltaSquare
    exact mul_nonneg (mul_nonneg hcL (le_of_lt hlogpos)) hr4L
  · calc
      deltaSquare d
          = (((d - 1 : Nat) : ℝ) / 2) * Real.log ((3 : ℝ) / 2) * (tRatio d) ^ 4 := rfl
      _ ≤ ((5 : ℝ) / 2) * (tRatio d) ^ 4 :=
            mul_le_mul_of_nonneg_right hcoefU hr4L
      _ ≤ ((5 : ℝ) / 2) * ((3 : ℝ) / 4) ^ 4 :=
            mul_le_mul_of_nonneg_left (le_of_lt hr4U) (by norm_num)
      _ ≤ 1 := by norm_num

/-- Uniform domain certificate for every model dimension in the certified grid. -/
theorem q3_model_bounds (d : Nat) (hd3 : 3 ≤ d) (hd11 : d ≤ 11) :
    0 < vB d ∧ vB d < 1 ∧ 0 ≤ deltaSquare d ∧ deltaSquare d ≤ 1 := by
  rcases q3_vB_bounds d hd3 hd11 with ⟨hvL, hvU⟩
  rcases q3_deltaSquare_bounds d hd3 hd11 with ⟨hdL, hdU⟩
  exact ⟨hvL, hvU, hdL, hdU⟩

end
end PCD
