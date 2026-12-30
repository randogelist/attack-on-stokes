import CollatzDeltaOne.Spine.Reserve

/-!
Numerical inequalities for the four scheduled arguments. The tangent at
26 gives a common affine lower bound for the quadratic in both exponents.
-/
namespace CollatzDeltaOne.GoodPaths.Schedule

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def xx (i : ℕ) : ℝ := 38 * Real.log 2 - 22/100 * (i:ℝ)

private theorem xx_lower (i : ℕ) :
    2633/100 - 22/100 * (i:ℝ) ≤ xx i := by
  unfold xx
  linarith only [Real.log_two_gt_d9]

private theorem xx_interval (i : ℕ) (hi : i ≤ 3) : 25 ≤ xx i ∧ xx i ≤ 27 := by
  have hc : (i:ℝ) ≤ 3 := by exact_mod_cast hi
  constructor
  · linarith only [xx_lower i, hc]
  · unfold xx
    linarith only [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) i]

private theorem a_tangent (x : ℝ) : 180*x - 3055 ≤ 56 * Reserve.a x := by
  unfold Reserve.a
  nlinarith only [sq_nonneg (x-26)]

private theorem a_cap {x : ℝ} (hl : 25 ≤ x) (hu : x ≤ 27) : Reserve.a x ≤ 36 := by
  have h : (x - 7/2)^2 ≤ (47/2:ℝ)^2 :=
    pow_le_pow_left₀ (by linarith only [hl]) (by linarith only [hu]) _
  unfold Reserve.a
  linarith only [h]

private theorem exp_drop (n : ℕ) (r M v : ℝ)
    (hr : 0 ≤ r) (hp : 0 < M) (hm : M ≤ (27/10 : ℝ)^n * (r+1))
    (hv : v ≤ -((n:ℝ) + r)) : Real.exp v ≤ 1/M := by
  have h₁ : (27/10 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hn := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10) h₁ n
  rw [← Real.exp_nat_mul, mul_one] at hn
  have hM : M ≤ Real.exp ((n:ℝ) + r) := by
    rw [Real.exp_add]
    exact hm.trans (mul_le_mul hn (Real.add_one_le_exp r)
      (by linarith only [hr]) (Real.exp_pos _).le)
  refine (Real.exp_le_exp.mpr hv).trans ?_
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hp hM

private theorem fine_at (i n : ℕ) (r M : ℝ)
    (hi : i ≤ 3) (hr : 0 ≤ r) (hp : 0 < M) (hm : M ≤ (27/10 : ℝ)^n * (r+1))
    (hv : xx i/2 - Reserve.a (xx i) ≤ -((n:ℝ)+r)) :
    Reserve.fine (xx i) ≤ 29000 * (5/2:ℝ) * 6 * (1/M) := by
  obtain ⟨hl,hu⟩ := xx_interval i hi
  have hs : Real.sqrt (xx i) ≤ 6 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hu]⟩
  have hq : Real.sqrt (Real.sqrt (xx i)) ≤ 5/2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hs]⟩
  have ha : Real.sqrt (Reserve.a (xx i)) ≤ 6 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [a_cap hl hu]⟩
  unfold Reserve.fine
  exact mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) ha
      (Real.sqrt_nonneg _) (by norm_num))
    (exp_drop n r M _ hr hp hm hv) (Real.exp_pos _).le (by norm_num)

theorem d0 : Reserve.fine (xx 0) ≤ 3/100 := by
  refine (fine_at 0 16 (9/10) 15000000 (by decide) (by norm_num)
    (by norm_num) (by norm_num) ?_).trans (by norm_num)
  have hl := xx_lower 0
  push_cast at hl ⊢
  linarith only [hl, a_tangent (xx 0)]

theorem d1 : Reserve.fine (xx 1) ≤ 5/100 := by
  refine (fine_at 1 16 (3/10) 10000000 (by decide) (by norm_num)
    (by norm_num) (by norm_num) ?_).trans (by norm_num)
  have hl := xx_lower 1
  push_cast at hl ⊢
  linarith only [hl, a_tangent (xx 1)]

theorem d2 : Reserve.fine (xx 2) ≤ 9/100 := by
  refine (fine_at 2 15 (7/10) 5000000 (by decide) (by norm_num)
    (by norm_num) (by norm_num) ?_).trans (by norm_num)
  have hl := xx_lower 2
  push_cast at hl ⊢
  linarith only [hl, a_tangent (xx 2)]

theorem h3 : Reserve.coarse (xx 3) ≤ 20000 := by
  obtain ⟨hl,hu⟩ := xx_interval 3 (by decide)
  have ha := mul_le_mul_of_nonneg_left (a_cap hl hu)
    (by linarith only [hl] : 0 ≤ xx 3)
  have hs : Real.sqrt (xx 3 * Reserve.a (xx 3)) ≤ 32 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [ha, hu]⟩
  have he : Real.exp (3 * xx 3 / 4 - Reserve.a (xx 3)) ≤ 1/4000 := by
    refine exp_drop 8 (7/10) 4000 _ (by norm_num) (by norm_num) (by norm_num) ?_
    have h := xx_lower 3
    push_cast at h ⊢
    linarith only [h, a_tangent (xx 3)]
  unfold Reserve.coarse
  calc
    _ ≤ 2000000 * (32:ℝ) * (1/4000) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) he
        (Real.exp_pos _).le (by norm_num)
    _ ≤ 20000 := by norm_num

end
end CollatzDeltaOne.GoodPaths.Schedule
