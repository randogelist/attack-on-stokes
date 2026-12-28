import Mathlib

/-! Equation (170). The dyadic normalizer is analytic at the evaluation
point and cancels the factor log 2 coming from the moving interval. -/

noncomputable section
namespace HilbertXII.Dirichlet

def logTwo : ℂ := (Real.log 2 : ℝ)

theorem logTwo_ne : logTwo ≠ 0 := by
  unfold logTwo
  exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

/-- Equation (170), evaluated in ordinary Dirichlet order at one.
The coefficient integral is the integral of a real polynomial. -/
def dyadic (j : ℕ) : ℂ :=
  2 * (-1 : ℂ) ^ j *
    ((∫ t in (0 : ℝ)..1, (∏ i ∈ Finset.range j, (t - (i : ℝ))) / (j.factorial : ℝ)) : ℝ) /
      (2 : ℂ) ^ j

def normalizer (s : ℂ) : ℂ :=
  2 * (2 : ℂ) ^ (-s) / (-Complex.log (1 - (2 : ℂ) ^ (-s)))

private theorem normalizer_arg_one :
    1 - (2 : ℂ) ^ (-1 : ℂ) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
  rw [Complex.cpow_neg_one, Complex.ofReal_inv]
  norm_num

private theorem normalizer_den_one :
    -Complex.log (1 - (2 : ℂ) ^ (-1 : ℂ)) = logTwo := by
  unfold logTwo
  rw [normalizer_arg_one, ← Complex.ofReal_log (show (0 : ℝ) ≤ 2⁻¹ by norm_num),
    Real.log_inv, Complex.ofReal_neg, neg_neg]

theorem normalizer_one : normalizer 1 = logTwo⁻¹ := by
  rw [normalizer, normalizer_den_one, Complex.cpow_neg_one,
    mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_div]

theorem normalizer_analytic : AnalyticAt ℂ normalizer 1 := by
  have h₂ : AnalyticAt ℂ (fun _ : ℂ => (2 : ℂ)) 1 := analyticAt_const
  have h₁ : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) 1 := analyticAt_const
  have hneg : AnalyticAt ℂ (fun s : ℂ => -s) 1 := analyticAt_id.neg
  have hp : AnalyticAt ℂ (fun s : ℂ => (2 : ℂ) ^ (-s)) 1 :=
    h₂.cpow hneg (Complex.ofNat_mem_slitPlane 2)
  have ha : AnalyticAt ℂ (fun s : ℂ => 1 - (2 : ℂ) ^ (-s)) 1 := h₁.sub hp
  have hcut : 1 - (2 : ℂ) ^ (-1 : ℂ) ∈ Complex.slitPlane := by
    rw [normalizer_arg_one, Complex.ofReal_mem_slitPlane]
    norm_num
  have hd : AnalyticAt ℂ (fun s : ℂ => -Complex.log (1 - (2 : ℂ) ^ (-s))) 1 :=
    (ha.clog hcut).neg
  have hne : -Complex.log (1 - (2 : ℂ) ^ (-1 : ℂ)) ≠ 0 := by
    rw [normalizer_den_one]
    exact logTwo_ne
  exact (h₂.mul hp).div hd hne

end HilbertXII.Dirichlet
end
