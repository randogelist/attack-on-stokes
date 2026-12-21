import QQRH_PartB.Spine.GaussianKernel

/-! Exact log-coordinate derivatives for the finite Abel integral. -/

namespace QQRHPrimeRootArithmetic.PartB
noncomputable section

def scoreBell (m h : ℕ) (b : Bool) (u : ℝ) : ℝ :=
  Real.exp (-((u - center m h b)^2) / (4 * heatTime h)) /
    Real.sqrt (4 * Real.pi * heatTime h)

def scoreDrift (m h : ℕ) (b : Bool) (u : ℝ) : ℝ :=
  (u - center m h b) / (2 * heatTime h)

def scoreSlope (m h : ℕ) (b : Bool) (u : ℝ) : ℝ :=
  -(1/2 + scoreDrift m h b u) * scoreBell m h b u

theorem gaussWeight_exp (m h : ℕ) (b : Bool) (u : ℝ) :
    gaussWeight m h b (Real.exp u) = Real.exp (-(u/2)) * scoreBell m h b u := by
  have ht : 0 < heatTime h := by unfold heatTime timeParam; positivity
  have hs : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  unfold gaussWeight scoreBell
  rw [Real.log_exp, Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi * heatTime h),
    hs, Real.exp_neg (u / 2)]
  field_simp
  <;> ring

theorem scoreBell_hasDerivAt (m h : ℕ) (b : Bool) (u : ℝ) :
    HasDerivAt (scoreBell m h b)
      (-scoreDrift m h b u * scoreBell m h b u) u := by
  have ht : 0 < heatTime h := by unfold heatTime timeParam; positivity
  have hd := (((((hasDerivAt_id' u).sub_const (center m h b)).pow 2).neg.div_const
    (4 * heatTime h)).exp.div_const (Real.sqrt (4 * Real.pi * heatTime h)))
  convert hd using 1
  all_goals first | rfl | (norm_num [scoreBell, scoreDrift] <;> field_simp <;> ring)

theorem scoreSlope_hasDerivAt (m h : ℕ) (b : Bool) (u : ℝ) :
    HasDerivAt (scoreSlope m h b)
      ((scoreDrift m h b u ^ 2 + scoreDrift m h b u / 2 - 1 / (2 * heatTime h)) *
        scoreBell m h b u) u := by
  have hr : HasDerivAt (scoreDrift m h b) (1 / (2 * heatTime h)) u :=
    ((hasDerivAt_id' u).sub_const (center m h b)).div_const (2 * heatTime h)
  have hd := ((hr.const_add ((1 : ℝ)/2)).neg).mul (scoreBell_hasDerivAt m h b u)
  convert hd using 1
  all_goals
    first | rfl | (try simp only [Pi.neg_apply, Pi.mul_apply, scoreSlope]) <;> ring

theorem gaussWeight_deriv_exp (m h : ℕ) (b : Bool) (u : ℝ) :
    Real.exp u * deriv (gaussWeight m h b) (Real.exp u) =
      Real.exp (-(u/2)) * scoreSlope m h b u := by
  have hx : Real.exp u ∈ Set.Ioi (0 : ℝ) := Real.exp_pos _
  have hf := (gaussWeight_smooth m h b).differentiableOn_one.differentiableAt
    (isOpen_Ioi.mem_nhds hx)
  have hc : HasDerivAt (fun x => gaussWeight m h b (Real.exp x))
      (deriv (gaussWeight m h b) (Real.exp u) * Real.exp u) u :=
    hf.hasDerivAt.comp u (Real.hasDerivAt_exp u)
  have he : (fun x => gaussWeight m h b (Real.exp x)) =
      (fun x : ℝ => Real.exp (-(x/2))) * scoreBell m h b := by
    funext x
    exact gaussWeight_exp m h b x
  rw [he] at hc
  have hl : HasDerivAt (fun x : ℝ => Real.exp (-(x/2)))
      (Real.exp (-(u/2)) * (-(1/2))) u :=
    ((hasDerivAt_id' u).div_const (2 : ℝ)).neg.exp
  rw [mul_comm (Real.exp u), hc.unique (hl.mul (scoreBell_hasDerivAt m h b u))]
  unfold scoreSlope
  ring

end
end QQRHPrimeRootArithmetic.PartB
