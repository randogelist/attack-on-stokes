import QQRH_PartB.Spine.BudgetBasis

/-!
The continuous main term. In logarithmic coordinates f(x) dx has total
mass exp(y/2 + t/4). One wider Gaussian controls both omitted tails.
-/
namespace QQRHPrimeRootArithmetic.PartB
open MeasureTheory
noncomputable section

private def tiltedScore (m h : ℕ) (b : Bool) (v : ℝ) : ℝ :=
  Real.exp (v / 2) * scoreBell m h b v

private theorem tiltedScore_total (m h : ℕ) (b : Bool) (ht : 0 < heatTime h) :
    Integrable (tiltedScore m h b) ∧
      (∫ v : ℝ, tiltedScore m h b v) = exactMain m h b := by
  let d := 1 / (4 * heatTime h)
  let z := center m h b + heatTime h
  let W := Real.sqrt (4 * Real.pi * heatTime h)
  have hd : 0 < d := by unfold d; positivity
  have hw : 0 < W := by unfold W; positivity
  have he : tiltedScore m h b = fun v : ℝ =>
      exactMain m h b * (Real.exp (-d * (v - z)^2) / W) := by
    funext v
    have hshift : v / 2 + -((v - center m h b)^2) / (4 * heatTime h) =
        center m h b / 2 + heatTime h / 4 + -d * (v - z)^2 := by
      unfold d z
      field_simp
      <;> ring
    unfold tiltedScore scoreBell exactMain W
    rw [← mul_div_assoc, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add, hshift]
  rw [he]
  constructor
  · exact (((integrable_exp_neg_mul_sq hd).comp_sub_right z).div_const W).const_mul _
  · rw [integral_const_mul, integral_div]
    have hi := integral_sub_right_eq_self (μ := volume)
      (fun x : ℝ => Real.exp (-d * x ^ 2)) z
    rw [hi, integral_gaussian]
    have hq : Real.pi / d = 4 * Real.pi * heatTime h := by
      unfold d
      field_simp
      <;> ring
    rw [hq]
    change exactMain m h b * (W / W) = exactMain m h b
    rw [div_self hw.ne', mul_one]

private theorem tiltedScore_change (m h : ℕ) (b : Bool) (a c : ℝ) :
    (∫ x in Real.exp a..Real.exp c, gaussWeight m h b x) =
      ∫ v in a..c, tiltedScore m h b v := by
  have hc : ContinuousOn (gaussWeight m h b) (Real.exp '' Set.uIcc a c) := by
    apply (gaussWeight_smooth m h b).continuousOn.mono
    rintro _ ⟨x, _, rfl⟩
    exact Real.exp_pos x
  have he := intervalIntegral.integral_comp_mul_deriv'
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn hc
  rw [← he]
  apply intervalIntegral.integral_congr
  intro v _
  change gaussWeight m h b (Real.exp v) * Real.exp v = tiltedScore m h b v
  rw [gaussWeight_exp, tiltedScore, mul_right_comm,
    ← Real.exp_add, show -(v / 2) + v = v / 2 by ring]

private theorem tiltedScore_loss {m h : ℕ} {b : Bool} {N a c : ℝ}
    (p : BudgetParams m h b N a c) :
    0 ≤ exactMain m h b - (∫ v in a..c, tiltedScore m h b v) ∧
    exactMain m h b - (∫ v in a..c, tiltedScore m h b v) ≤
      2 * Real.exp (-(N/8)) := by
  let D := (Set.Ioc a c)ᶜ
  let W := wide (heatTime h) (center m h b + heatTime h)
  have hD : MeasurableSet D := measurableSet_Ioc.compl
  obtain ⟨hi, htot⟩ := tiltedScore_total m h b p.tpos
  obtain ⟨hw, hmass⟩ := wide_integral p.tpos (center m h b + heatTime h)
  have hs : exactMain m h b - (∫ v in a..c, tiltedScore m h b v) =
      ∫ v in D, tiltedScore m h b v := by
    rw [intervalIntegral.integral_of_le p.ac, ← htot,
      ← integral_add_compl (s := Set.Ioc a c) measurableSet_Ioc hi]
    exact add_sub_cancel_left _ _
  rw [hs]
  constructor
  · have ht := p.tpos
    exact setIntegral_nonneg hD (fun _ _ => by unfold tiltedScore scoreBell; positivity)
  have hw' : Integrable (fun v => Real.exp (-(N/8)) * W v) :=
    hw.const_mul _
  calc
    _ ≤ ∫ v in D, Real.exp (-(N/8)) * W v := by
      apply setIntegral_mono_on hi.integrableOn hw'.integrableOn hD
      intro v hv
      refine p.bell_tail (v := v) ?_
      rcases le_or_gt v a with lo | hi'
      · exact Or.inl lo
      · exact Or.inr (le_of_not_gt fun hcv => hv ⟨hi', hcv.le⟩)
    _ ≤ ∫ v : ℝ, Real.exp (-(N/8)) * W v := by
      apply setIntegral_le_integral hw'
      refine Filter.Eventually.of_forall fun v => ?_
      change 0 ≤ Real.exp (-(N/8)) * W v
      have ht := p.tpos
      unfold W wide
      positivity
    _ ≤ _ := by
      unfold W
      rw [integral_const_mul, hmass, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem budget_main_ibp (m h : ℕ) (b : Bool) {a c : ℝ} (hac : a ≤ c) :
    (∫ x in Real.exp a..Real.exp c, deriv (gaussWeight m h b) x * x) =
      Real.exp c * gaussWeight m h b (Real.exp c) -
      Real.exp a * gaussWeight m h b (Real.exp a) -
      ∫ v in a..c, tiltedScore m h b v := by
  have incl : Set.uIcc (Real.exp a) (Real.exp c) ⊆ Set.Ioi (0 : ℝ) := by
    rw [Set.uIcc_of_le (Real.exp_le_exp.mpr hac)]
    exact fun _ hx => (Real.exp_pos a).trans_le hx.1
  have hd : ∀ x ∈ Set.uIcc (Real.exp a) (Real.exp c),
      HasDerivAt (gaussWeight m h b) (deriv (gaussWeight m h b) x) x := by
    intro x hx
    exact ((gaussWeight_smooth m h b).differentiableOn_one.differentiableAt
      (isOpen_Ioi.mem_nhds (incl hx))).hasDerivAt
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x : ℝ => x) (u' := fun _ => 1) (v := gaussWeight m h b)
    (v' := deriv (gaussWeight m h b)) (fun x _ => hasDerivAt_id' x) hd
    intervalIntegrable_const ((gaussWeight_deriv_continuous m h b).mono incl).intervalIntegrable
  simp only [one_mul] at hi
  rw [← tiltedScore_change, ← hi]
  exact intervalIntegral.integral_congr fun x _ => mul_comm _ _

theorem budget_main {m h : ℕ} {b : Bool} {N a c : ℝ}
    (p : BudgetParams m h b N a c) :
    |exactMain m h b + ∫ x in Real.exp a..Real.exp c,
      deriv (gaussWeight m h b) x * x| ≤ 4 * Real.exp (-(N / 8)) := by
  have hleft := p.boundary_tail (v := a) (Or.inl le_rfl)
  have hright := p.boundary_tail (v := c) (Or.inr le_rfl)
  rw [mul_comm (gaussWeight m h b (Real.exp a))] at hleft
  rw [mul_comm (gaussWeight m h b (Real.exp c))] at hright
  obtain ⟨hal, hau⟩ := abs_le.mp hleft
  obtain ⟨hcl, hcu⟩ := abs_le.mp hright
  obtain ⟨hlo, hhi⟩ := tiltedScore_loss p
  rw [budget_main_ibp m h b p.ac]
  exact abs_le.mpr ⟨by linarith only [hal,hau,hcl,hcu,hlo,hhi],
    by linarith only [hal,hau,hcl,hcu,hlo,hhi]⟩

end
end QQRHPrimeRootArithmetic.PartB
