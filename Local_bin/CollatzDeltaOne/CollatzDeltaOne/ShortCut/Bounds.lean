import CollatzDeltaOne.Spine.Reserve

/-!
Numerical part of the rank 2^38 argument. The three comparisons in
good_rank are the one-sided estimates still required from NC113.
-/

namespace CollatzDeltaOne.ShortCut

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def x : ℝ := 38 * Real.log 2

theorem x_bounds : 2633/100 ≤ x ∧ x ≤ 132/5 := by
  unfold x
  constructor
  · linarith only [Real.log_two_gt_d9]
  · linarith only [Real.log_two_lt_d9]

private theorem exp_int_lower (n : ℕ) : (27/10 : ℝ)^n ≤ Real.exp (n : ℝ) := by
  have he : (27/10 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27/10) he n
  rw [← Real.exp_nat_mul, mul_one] at h
  exact h

private theorem exp_neg_upper {v t d : ℝ} (hv : v ≤ -t) (hd : 0 < d)
    (ht : d ≤ Real.exp t) : Real.exp v ≤ 1 / d := by
  refine (Real.exp_le_exp.mpr hv).trans ?_
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hd ht

private theorem a_upper {y : ℝ} (hl : 25 ≤ y) (hu : y ≤ 27) :
    Reserve.a y ≤ 36 := by
  have h : (y - 7/2)^2 ≤ (24 : ℝ)^2 :=
    pow_le_pow_left₀ (by linarith only [hl]) (by linarith only [hu]) _
  unfold Reserve.a
  linarith only [h]

private theorem fine_prefactor {y : ℝ} (hl : 25 ≤ y) (hu : y ≤ 27) :
    29000 * Real.sqrt (Real.sqrt y) * Real.sqrt (Reserve.a y) ≤ 435000 := by
  have hs : Real.sqrt y ≤ 6 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hu]⟩
  have hq : Real.sqrt (Real.sqrt y) ≤ 5/2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hs]⟩
  have hr : Real.sqrt (Reserve.a y) ≤ 6 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [a_upper hl hu]⟩
  calc
    _ ≤ 29000 * (5/2 : ℝ) * 6 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num))
        hr (Real.sqrt_nonneg _) (by norm_num)
    _ ≤ 435000 := by norm_num

theorem fine_first : Reserve.fine x ≤ 3/100 := by
  obtain ⟨hl,hu⟩ := x_bounds
  have hsq : (2283/100 : ℝ)^2 ≤ (x - 7/2)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hl]) _
  have hv : x/2 - Reserve.a x ≤ -(16 + 2/5 + 2/5) := by
    unfold Reserve.a
    linarith only [hsq, hu]
  have h₁ : (27/10 : ℝ)^16 ≤ Real.exp 16 := by simpa using exp_int_lower 16
  have h₂ : (7/5 : ℝ) ≤ Real.exp (2/5) := by
    linarith only [Real.add_one_le_exp (2/5)]
  have he : (15000000 : ℝ) ≤ Real.exp (16 + 2/5 + 2/5) := by
    rw [Real.exp_add, Real.exp_add]
    refine le_trans (by norm_num :
      (15000000 : ℝ) ≤ (27/10 : ℝ)^16 * (7/5) * (7/5)) ?_
    exact mul_le_mul (mul_le_mul h₁ h₂ (by norm_num) (Real.exp_pos _).le)
      h₂ (by norm_num) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hp := fine_prefactor (y := x) (by linarith only [hl]) (by linarith only [hu])
  unfold Reserve.fine
  calc
    _ ≤ 435000 * ((1 : ℝ) / 15000000) :=
      mul_le_mul hp (exp_neg_upper hv (by norm_num) he) (Real.exp_pos _).le (by norm_num)
    _ ≤ 3/100 := by norm_num

theorem fine_second : Reserve.fine (x - 11/50) ≤ 5/100 := by
  obtain ⟨hl,hu⟩ := x_bounds
  have hsq : (2261/100 : ℝ)^2 ≤ (x - 11/50 - 7/2)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hl]) _
  have hv : (x - 11/50)/2 - Reserve.a (x - 11/50) ≤ -(16 + 1/5) := by
    unfold Reserve.a
    linarith only [hsq, hu]
  have h₁ : (27/10 : ℝ)^16 ≤ Real.exp 16 := by simpa using exp_int_lower 16
  have h₂ : (6/5 : ℝ) ≤ Real.exp (1/5) := by
    linarith only [Real.add_one_le_exp (1/5)]
  have he : (9000000 : ℝ) ≤ Real.exp (16 + 1/5) := by
    rw [Real.exp_add]
    exact le_trans (by norm_num : (9000000 : ℝ) ≤ (27/10 : ℝ)^16 * (6/5))
      (mul_le_mul h₁ h₂ (by norm_num) (Real.exp_pos _).le)
  have hp := fine_prefactor (y := x - 11/50) (by linarith only [hl]) (by linarith only [hu])
  unfold Reserve.fine
  calc
    _ ≤ 435000 * ((1 : ℝ) / 9000000) :=
      mul_le_mul hp (exp_neg_upper hv (by norm_num) he) (Real.exp_pos _).le (by norm_num)
    _ ≤ 5/100 := by norm_num

theorem coarse_third : Reserve.coarse (x - 22/50) ≤ 9000 := by
  obtain ⟨hl,hu⟩ := x_bounds
  have hsq : (2239/100 : ℝ)^2 ≤ (x - 22/50 - 7/2)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hl]) _
  have hv : 3 * (x - 22/50)/4 - Reserve.a (x - 22/50) ≤ -9 := by
    unfold Reserve.a
    linarith only [hsq, hu]
  have h₁ : (27/10 : ℝ)^9 ≤ Real.exp 9 := by simpa using exp_int_lower 9
  have he : (7500 : ℝ) ≤ Real.exp 9 :=
    (by norm_num : (7500 : ℝ) ≤ (27/10 : ℝ)^9).trans h₁
  have ha := a_upper (y := x - 22/50) (by linarith only [hl]) (by linarith only [hu])
  have ht := mul_le_mul_of_nonneg_left ha (by linarith only [hl] : 0 ≤ x - 22/50)
  have hs : Real.sqrt ((x - 22/50) * Reserve.a (x - 22/50)) ≤ 32 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [ht, hu]⟩
  unfold Reserve.coarse
  calc
    _ ≤ 2000000 * (32 : ℝ) * (1 / 7500) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num))
        (exp_neg_upper hv (by norm_num) he) (Real.exp_pos _).le (by norm_num)
    _ ≤ 9000 := by norm_num

theorem good_rank {g a b c : ℝ} (hg : 13/100 ≤ g)
    (hf : g - a ≤ Reserve.fine x * Real.sqrt b + 1/10^30)
    (hs : b - a ≤ Reserve.fine (x - 11/50) * Real.sqrt c + 1/10^30)
    (ht : c - a ≤ Reserve.coarse (x - 22/50) + 1/10^30) :
    6/100 < a := by
  by_contra! ha
  have hc : c ≤ 9001 := by linarith only [ht, ha, coarse_third]
  have hsc : Real.sqrt c ≤ 95 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hc]⟩
  have h₂ := mul_le_mul_of_nonneg_right fine_second (Real.sqrt_nonneg c)
  have hb : b ≤ (11/5 : ℝ)^2 := by linarith only [hs, ha, h₂, hsc]
  have hsb : Real.sqrt b ≤ 11/5 := Real.sqrt_le_iff.mpr ⟨by norm_num, hb⟩
  have h₁ := mul_le_mul_of_nonneg_right fine_first (Real.sqrt_nonneg b)
  linarith only [hg, hf, ha, h₁, hsb]

end
end CollatzDeltaOne.ShortCut
