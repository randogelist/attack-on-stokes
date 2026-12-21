import QQRH_PartB.Spine.BudgetBasis

/-! The derivative integral below the cutoff and the endpoint at the upper cutoff. -/
namespace QQRHPrimeRootArithmetic.PartB
open MeasureTheory
noncomputable section

private theorem budget_log4 : 0 ≤ Real.log 4 ∧ Real.log 4 ≤ 2 := by
  refine ⟨Real.log_nonneg (by norm_num), ?_⟩
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The extra factor from the change of variables cancels the inverse
    exponential in the derivative. The remaining tilt is exp(v/2). -/
private theorem budget_low_change (m h : ℕ) (b : Bool) (a : ℝ) :
    (∫ x in (1 : ℝ)..Real.exp a, |deriv (gaussWeight m h b) x| * (Real.log 4 * x)) =
      ∫ v in (0 : ℝ)..a, Real.log 4 * (Real.exp (v / 2) * |scoreSlope m h b v|) := by
  let g : ℝ → ℝ := fun x => |deriv (gaussWeight m h b) x| * (Real.log 4 * x)
  have hc : ContinuousOn g (Real.exp '' Set.uIcc (0 : ℝ) a) := by
    have hd : ContinuousOn (deriv (gaussWeight m h b)) (Real.exp '' Set.uIcc (0 : ℝ) a) := by
      refine (gaussWeight_deriv_continuous m h b).mono ?_
      rintro _ ⟨v, _, rfl⟩
      exact Real.exp_pos v
    exact hd.abs.mul (continuousOn_const.mul continuousOn_id)
  have he := intervalIntegral.integral_comp_mul_deriv'
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn hc
  rw [Real.exp_zero] at he
  refine he.symm.trans (intervalIntegral.integral_congr ?_)
  intro v _
  have hd := congrArg (fun z : ℝ => |z|) (gaussWeight_deriv_exp m h b v)
  simp only [abs_mul, abs_of_pos (Real.exp_pos _)] at hd
  have ht : Real.exp (-(v / 2)) * Real.exp v = Real.exp (v / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change |deriv (gaussWeight m h b) (Real.exp v)| * (Real.log 4 * Real.exp v) *
      Real.exp v = Real.log 4 * (Real.exp (v / 2) * |scoreSlope m h b v|)
  calc
    _ = Real.log 4 * ((Real.exp v * |deriv (gaussWeight m h b) (Real.exp v)|) *
        Real.exp v) := by ring
    _ = _ := by rw [hd, ← ht]; ring

theorem budget_low {m h : ℕ} {b : Bool} {N a c : ℝ} (p : BudgetParams m h b N a c) :
    (∫ x in (1 : ℝ)..Real.exp a, |deriv (gaussWeight m h b) x| * (Real.log 4 * x)) ≤
      2 * N * Real.exp (-(N / 8)) := by
  rw [budget_low_change]
  let F : ℝ → ℝ := fun v => Real.log 4 * (Real.exp (v / 2) * |scoreSlope m h b v|)
  have hi : ‖∫ v in (0 : ℝ)..a, F v‖ ≤ 2 * Real.exp (-(N / 8)) * |a - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro v hv
    rw [Set.uIoc_of_le p.apos.le] at hv
    have hw := p.wide_tail (v := v) (Or.inl hv.2)
    have hs := mul_le_mul_of_nonneg_left (p.slope_wide v) (Real.exp_pos (v / 2)).le
    rw [mul_left_comm (Real.exp (v / 2)) ((5 : ℝ) / 8)] at hs
    have hb : Real.exp (v / 2) * |scoreSlope m h b v| ≤ Real.exp (-(N / 8)) := by
      linarith only [hw, hs, Real.exp_pos (-(N / 8))]
    have hpos := mul_nonneg (Real.exp_pos (v / 2)).le (abs_nonneg (scoreSlope m h b v))
    have hF : 0 ≤ F v := mul_nonneg budget_log4.1 hpos
    rw [Real.norm_eq_abs, abs_of_nonneg hF]
    exact mul_le_mul budget_log4.2 hb hpos (by norm_num)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos p.apos] at hi
  have ha : a ≤ N := by linarith only [p.left, p.npos]
  calc
    _ ≤ 2 * Real.exp (-(N / 8)) * a := (le_abs_self _).trans hi
    _ ≤ 2 * Real.exp (-(N / 8)) * N := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = _ := by ring

theorem budget_boundary {m h : ℕ} {b : Bool} {N a c : ℝ} (p : BudgetParams m h b N a c) :
    gaussWeight m h b (Real.exp c) * (Real.log 4 * Real.exp c) ≤
      2 * Real.exp (-(N / 8)) := by
  have hb := p.boundary_tail (v := c) (Or.inr le_rfl)
  calc
    _ = Real.log 4 * (gaussWeight m h b (Real.exp c) * Real.exp c) := by ring
    _ ≤ Real.log 4 * |gaussWeight m h b (Real.exp c) * Real.exp c| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) budget_log4.1
    _ ≤ _ := mul_le_mul budget_log4.2 hb (abs_nonneg _) (by norm_num)

end
end QQRHPrimeRootArithmetic.PartB
