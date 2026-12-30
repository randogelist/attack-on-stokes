import CollatzDeltaOne.Spine.Reserve

namespace CollatzDeltaOne.ShortRank

open Reserve
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

def Close (g b e f : ℝ) : Prop :=
  0 ≤ e ∧ 0 ≤ f ∧
  g - b ≤ fine (53/2) * Real.sqrt e + 1 / 10^30 ∧
  e - b ≤ fine (53/2 - 11/50) * Real.sqrt f + 1 / 10^30 ∧
  f - b ≤ coarse (53/2 - 22/50) + 1 / 10^30

private theorem exp_lower (n : ℕ) :
    (27/10 : ℝ)^n ≤ Real.exp (n : ℝ) := by
  have h₁ : (27/10 : ℝ) ≤ Real.exp 1 := by
    linarith only [Real.exp_one_gt_d9]
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27/10) h₁ n
  rw [← Real.exp_nat_mul, mul_one] at h
  exact h

private theorem exp_upper {x v D : ℝ} (hx : x ≤ -v)
    (hD : 0 < D) (hv : D ≤ Real.exp v) :
    Real.exp x ≤ 1 / D := by
  refine (Real.exp_le_exp.mpr hx).trans ?_
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hD hv

private theorem fine_aux {x D : ℝ} (hx : x ≤ 27) (ha : a x ≤ 36)
    (he : Real.exp (x / 2 - a x) ≤ 1 / D) :
    fine x ≤ 29000 * (5/2 : ℝ) * 6 * (1 / D) := by
  have hs : Real.sqrt x ≤ 6 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hx]⟩
  have hq : Real.sqrt (Real.sqrt x) ≤ 5/2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hs]⟩
  have hr : Real.sqrt (a x) ≤ 6 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [ha]⟩
  unfold fine
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num))
    hr (Real.sqrt_nonneg _) (by norm_num)) he (Real.exp_pos _).le (by norm_num)

theorem fine_first : fine (53/2) ≤ 22/1000 := by
  have h₁ : (27/10 : ℝ)^17 ≤ Real.exp 17 := by
    simpa using exp_lower 17
  have h₂ : (20000000 : ℝ) ≤ Real.exp 17 :=
    (by norm_num : (20000000 : ℝ) ≤ (27/10 : ℝ)^17).trans h₁
  have he := exp_upper (D := 20000000)
    (show (53/2 : ℝ) / 2 - a (53/2) ≤ -17 by norm_num [a])
    (by norm_num) h₂
  exact (fine_aux (x := 53/2) (by norm_num) (by norm_num [a]) he).trans
    (by norm_num)

theorem fine_second : fine (53/2 - 11/50) ≤ 4/100 := by
  have h₁ : (27/10 : ℝ)^16 ≤ Real.exp 16 := by
    simpa using exp_lower 16
  have h₂ : (17/10 : ℝ) ≤ Real.exp (7/10) := by
    linarith only [Real.add_one_le_exp (7/10)]
  have h₃ : (13000000 : ℝ) ≤ Real.exp (16 + 7/10) := by
    rw [Real.exp_add]
    exact (by norm_num : (13000000 : ℝ) ≤ (27/10 : ℝ)^16 * (17/10)).trans
      (mul_le_mul h₁ h₂ (by norm_num) (Real.exp_pos _).le)
  have he := exp_upper (D := 13000000)
    (show (53/2 - 11/50 : ℝ) / 2 - a (53/2 - 11/50) ≤ -(16 + 7/10)
      by norm_num [a])
    (by norm_num) h₃
  exact (fine_aux (x := 53/2 - 11/50) (by norm_num) (by norm_num [a]) he).trans
    (by norm_num)

theorem coarse_third : coarse (53/2 - 22/50) ≤ 10000 := by
  have h₁ : (27/10 : ℝ)^9 ≤ Real.exp 9 := by
    simpa using exp_lower 9
  have h₂ : (7000 : ℝ) ≤ Real.exp 9 :=
    (by norm_num : (7000 : ℝ) ≤ (27/10 : ℝ)^9).trans h₁
  have he := exp_upper (D := 7000)
    (show 3 * (53/2 - 22/50 : ℝ) / 4 - a (53/2 - 22/50) ≤ -9
      by norm_num [a])
    (by norm_num) h₂
  have hs : Real.sqrt ((53/2 - 22/50) * a (53/2 - 22/50)) ≤ 30 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [a]⟩
  unfold coarse
  calc
    _ ≤ 2000000 * (30 : ℝ) * (1 / 7000) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) he
        (Real.exp_pos _).le (by norm_num)
    _ ≤ 10000 := by norm_num

theorem closed {g b e f : ℝ} (hg : 9/100 ≤ g) (hc : Close g b e f) :
    1/100 ≤ b := by
  obtain ⟨_, _, h₁, h₂, h₃⟩ := hc
  by_contra hb
  have hb' : b < 1/100 := lt_of_not_ge hb
  have hf : Real.sqrt f ≤ 101 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hb', h₃, coarse_third]⟩
  have h₂' := mul_le_mul_of_nonneg_right fine_second (Real.sqrt_nonneg f)
  have he : Real.sqrt e ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hb', h₂, h₂', hf]⟩
  have h₁' := mul_le_mul_of_nonneg_right fine_first (Real.sqrt_nonneg e)
  linarith only [hb', hg, h₁, h₁', he]

end
end CollatzDeltaOne.ShortRank
