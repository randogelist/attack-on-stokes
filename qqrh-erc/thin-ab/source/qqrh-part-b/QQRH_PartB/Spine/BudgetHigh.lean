import QQRH_PartB.Spine.BudgetBasis

/-! The derivative integral on the upper part of the Gaussian budget.
After the exponential substitution, the square-root term only needs
the unshifted wide bell. The term with the square of the logarithm
uses the wide bell translated by twice the heat time. -/
namespace QQRHPrimeRootArithmetic.PartB
open MeasureTheory
noncomputable section

private def highIntegrand (m h : ℕ) (b : Bool) (A S a x : ℝ) : ℝ :=
  |deriv (gaussWeight m h b) x| * sourceMajorant A S (Real.exp a) x

private def highLogIntegrand (m h : ℕ) (b : Bool) (A S a v : ℝ) : ℝ :=
  |scoreSlope m h b v| *
    (A * ((v+a)^2 * Real.exp (v/2-a) + (v+S) * Real.exp (-(v/2))) + 2)

private theorem high_change_point (m h : ℕ) (b : Bool) (A S a v : ℝ) :
    (highIntegrand m h b A S a ∘ Real.exp) v * Real.exp v =
      highLogIntegrand m h b A S a v := by
  have hd := congrArg (fun z : ℝ => |z|) (gaussWeight_deriv_exp m h b v)
  simp only [abs_mul, abs_of_pos (Real.exp_pos _)] at hd
  have hx : Real.exp (-(v/2)) * Real.exp v / Real.exp a = Real.exp (v/2-a) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  have hs : Real.exp (-(v/2)) * Real.sqrt (Real.exp v) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add,
      show -(v/2) + v * (1/2) = 0 by ring, Real.exp_zero]
  calc
    _ = |scoreSlope m h b v| *
        (Real.exp (-(v/2)) * sourceMajorant A S (Real.exp a) (Real.exp v)) := by
      simp only [Function.comp_apply, highIntegrand]
      rw [mul_right_comm, mul_comm |deriv (gaussWeight m h b) (Real.exp v)|, hd]
      ring
    _ = _ := by
      unfold highLogIntegrand sourceMajorant
      rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp, ← hx]
      linear_combination 2 * |scoreSlope m h b v| * hs

private theorem high_change (m h : ℕ) (b : Bool) (A S a c : ℝ) :
    (∫ x in Real.exp a..Real.exp c, highIntegrand m h b A S a x) =
      ∫ v in a..c, highLogIntegrand m h b A S a v := by
  have hc : ContinuousOn (highIntegrand m h b A S a) (Real.exp '' Set.uIcc a c) := by
    have hc' : ContinuousOn (sourceMajorant A S (Real.exp a)) (Set.Ioi 0) := by
      intro x hx
      have hx' : 0 < x := hx
      apply ContinuousAt.continuousWithinAt
      unfold sourceMajorant
      fun_prop (disch := positivity)
    refine ((gaussWeight_deriv_continuous m h b).abs.mul hc').mono ?_
    rintro _ ⟨v, _, rfl⟩
    exact Real.exp_pos v
  have he := intervalIntegral.integral_comp_mul_deriv'
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn hc
  rw [← he]
  simp_rw [high_change_point]

private theorem high_wide_integral {t a c : ℝ} (ht : 0 < t) (hac : a ≤ c) (y : ℝ) :
    (∫ v in a..c, wide t y v) ≤ 3 / 2 := by
  have hn : ∀ v, 0 ≤ wide t y v := by intro v; unfold wide; positivity
  obtain ⟨hw, hw'⟩ := wide_integral ht y
  rw [intervalIntegral.integral_of_le hac]
  calc
    _ ≤ ∫ v, wide t y v := setIntegral_le_integral hw (Filter.Eventually.of_forall hn)
    _ = Real.sqrt 2 := hw'
    _ ≤ _ := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem high_point {m h : ℕ} {b : Bool} {N a c A S v : ℝ}
    (p : BudgetParams m h b N a c) (hA : 0 < A) (hv : v ∈ Set.Icc a c) :
    highLogIntegrand m h b A S a v ≤
      (A * (16 * N^2) * Real.exp (-(N/8))) *
        wide (heatTime h) (center m h b + 2 * heatTime h) v +
      (A * (3 * N + |S|) * Real.exp (-(N/8)) + 5/4) *
        wide (heatTime h) (center m h b) v := by
  have ht := p.tpos
  have hN := p.npos
  have hw (y : ℝ) : 0 ≤ wide (heatTime h) y v := by unfold wide; positivity
  have hs := p.slope_wide v
  have hd : |scoreSlope m h b v| ≤ wide (heatTime h) (center m h b) v := by
    linarith only [hs, hw (center m h b)]
  have he₁ : |scoreSlope m h b v| * Real.exp (v/2-a) ≤
      Real.exp (-(N/8)) * wide (heatTime h) (center m h b + 2 * heatTime h) v := by
    calc
      _ ≤ wide (heatTime h) (center m h b) v * Real.exp (v/2-a) :=
        mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le
      _ = Real.exp (v/2) * wide (heatTime h) (center m h b) v / Real.exp a := by
        rw [Real.exp_sub]
        ring
      _ = Real.exp (center m h b / 2 + heatTime h / 2) / Real.exp a *
          wide (heatTime h) (center m h b + 2 * heatTime h) v := by
        rw [p.tilt_wide v]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right p.tilt_cut (hw _)
  have he₂ : |scoreSlope m h b v| * Real.exp (-(v/2)) ≤
      Real.exp (-(N/8)) * wide (heatTime h) (center m h b) v := by
    rw [mul_comm |scoreSlope m h b v|]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hv.1, p.left])) hd
      (abs_nonneg _) (Real.exp_pos _).le
  have hsq : (v+a)^2 ≤ 16 * N^2 := by
    have hu : v+a ≤ 4*N := by linarith [p.left, hv.2, p.chi]
    have hl : 0 ≤ v+a := by linarith [p.apos, hv.1]
    exact (pow_le_pow_left₀ hl hu 2).trans (le_of_eq (by ring))
  have hl : v+S ≤ 3*N + |S| := add_le_add (hv.2.trans p.chi) (le_abs_self S)
  have h₁ := mul_le_mul hsq he₁ (by positivity) (by positivity)
  have h₂ := mul_le_mul hl he₂ (by positivity) (by positivity)
  have htot := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hA.le
  unfold highLogIntegrand
  linarith only [htot, hs]

theorem budget_high {m h : ℕ} {b : Bool} {N a c A S : ℝ}
    (p : BudgetParams m h b N a c) (hA : 0 < A) :
    (∫ x in Real.exp a..Real.exp c,
      |deriv (gaussWeight m h b) x| * sourceMajorant A S (Real.exp a) x) ≤
      2 + A * (64 * N ^ 2 + 8 * N + 2 * |S|) * Real.exp (-(N / 8)) := by
  let W := wide (heatTime h) (center m h b)
  let V := wide (heatTime h) (center m h b + 2 * heatTime h)
  let B := A * (16 * N^2) * Real.exp (-(N/8))
  let C := A * (3*N + |S|) * Real.exp (-(N/8)) + 5/4
  have hN := p.npos
  have hb : 0 ≤ B := by unfold B; positivity
  have hc : 0 ≤ C := by unfold C; positivity
  have hw : Continuous W := by unfold W wide; fun_prop
  have hv : Continuous V := by unfold V wide; fun_prop
  have hbw : Continuous (fun v => C * W v) := continuous_const.mul hw
  have hbv : Continuous (fun v => B * V v) := continuous_const.mul hv
  have hcont : Continuous (highLogIntegrand m h b A S a) := by
    unfold highLogIntegrand scoreSlope scoreDrift scoreBell
    fun_prop
  change (∫ x in Real.exp a..Real.exp c, highIntegrand m h b A S a x) ≤ _
  rw [high_change]
  calc
    _ ≤ ∫ v in a..c, B * V v + C * W v :=
      intervalIntegral.integral_mono_on p.ac (hcont.intervalIntegrable a c)
        ((hbv.add hbw).intervalIntegrable a c) (fun _ hx => high_point (S := S) p hA hx)
    _ = B * (∫ v in a..c, V v) + C * (∫ v in a..c, W v) := by
      rw [intervalIntegral.integral_add (hbv.intervalIntegrable a c) (hbw.intervalIntegrable a c),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ B * (3/2) + C * (3/2) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (high_wide_integral p.tpos p.ac (center m h b + 2 * heatTime h)) hb)
        (mul_le_mul_of_nonneg_left (high_wide_integral p.tpos p.ac (center m h b)) hc)
    _ ≤ _ := by
      have hgap : 0 ≤ A * (40 * N^2 + 7/2 * N + 1/2 * |S|) * Real.exp (-(N/8)) := by
        positivity
      unfold B C
      linarith only [hgap]

end
end QQRHPrimeRootArithmetic.PartB
