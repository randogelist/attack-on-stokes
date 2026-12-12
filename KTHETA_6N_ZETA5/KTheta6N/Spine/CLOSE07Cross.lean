import KTheta6N.Spine.KThetaH1OneCircleJensen
import KTheta6N.Spine.KThetaH1AllPairsFromMo
import KTheta6N.Spine.CLOSE07Arcwise

/-! Locally scoped derivative of KThetaH1CrossClippedJensen.lean: only dependency and namespace names were adapted. Candidate; no Lean run. -/

/-!
Research candidate, not compiled or axiom-audited.

The local smoothing estimate is reduced to an explicit one-dimensional
clipped logarithmic integral over the actual comparison arc. No small-ball
or layer-cake estimate is assumed to have been proved in this file.
-/

open MeasureTheory intervalIntegral Filter

namespace KTheta.CLOSE07Cross
noncomputable section

/-- Jensen's circle mean in the `log(max radius distance)` form, including
the zero-distance case. -/
theorem normalized_circle_log_max (c a : ℂ) (rho : ℝ) (hrho : 0 < rho) :
    (2*Real.pi)⁻¹ *
      (∫ theta in (0:ℝ)..2*Real.pi,
        Real.log ‖c + (rho:ℂ) * Complex.exp ((theta:ℂ)*Complex.I) - a‖) =
      Real.log (max rho ‖c-a‖) := by
  rw [H1OneCircleJensen.normalized_circle_log c a rho hrho]
  by_cases hdist : ‖c-a‖ = 0
  · simp [hdist, Real.posLog_apply, max_eq_left (le_of_lt hrho)]
  · have hdpos : 0 < ‖c-a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdist)
    have hratio : 0 < rho⁻¹ * ‖c-a‖ := mul_pos (inv_pos.mpr hrho) hdpos
    have hsplit : Real.log (rho⁻¹ * ‖c-a‖) =
        -Real.log rho + Real.log ‖c-a‖ := by
      rw [Real.log_mul (inv_ne_zero (ne_of_gt hrho)) hdist, Real.log_inv]
    by_cases hle : ‖c-a‖ ≤ rho
    · have hratio_le : rho⁻¹ * ‖c-a‖ ≤ 1 := by
        rw [inv_mul_eq_div, div_le_one hrho]
        exact hle
      have hlog : Real.log (rho⁻¹ * ‖c-a‖) ≤ 0 :=
        Real.log_nonpos (le_of_lt hratio) hratio_le
      rw [Real.posLog_apply, max_eq_left hlog, add_zero, max_eq_left hle]
    · have hge : rho ≤ ‖c-a‖ := le_of_not_ge hle
      have hratio_ge : 1 ≤ rho⁻¹ * ‖c-a‖ := by
        rw [inv_mul_eq_div, one_le_div hrho]
        exact hge
      have hlog : 0 ≤ Real.log (rho⁻¹ * ‖c-a‖) := Real.log_nonneg hratio_ge
      rw [Real.posLog_apply, max_eq_right hlog, max_eq_right hge, hsplit]
      ring

/-- The actual frozen arc coordinate. -/
def arcPoint (j : Fin 10) (phi : ℝ) : ℝ :=
  (MoEnergyAmend.comparisonRadius j)^2 / 2 * (1 + Real.cos phi)

/-- The exact one-dimensional clipped mean. -/
def clippedMean (j : Fin 10) (c rho : ℝ) : ℝ :=
  (2*Real.pi)⁻¹ * ∫ phi in (0:ℝ)..2*Real.pi,
    Real.log (max rho |c - arcPoint j phi|)

/-- Fubini and Jensen identify each actual circle--arc pair with its clipped
one-dimensional mean. Pair integrability is supplied by the separate Mo port.
-/
theorem actual_pair_eq_clippedMean (n : ℕ) (x : Fin (6*n) → ℝ)
    (rho : ℝ) (hrho : 0 < rho) (i : Fin (6*n)) (j : Fin 10) :
    FirstEnergy.probabilityPairInt
      (MoEnergyAmend.atomCurve n x rho) SecondEnergy.logKernel
        (Sum.inl i) (Sum.inr j) = clippedMean j ((x i)^2) rho := by
  have hint := H1AllPairsFromMo.atom_pair_integrable n x hrho
    (Sum.inl i) (Sum.inr j)
  have hpi : (2*Real.pi:ℝ) ≠ 0 := by positivity
  unfold FirstEnergy.probabilityPairInt Stage3.Arch.ZeroMass.pairInt
    clippedMean
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  rw [MeasureTheory.integral_integral_swap hint]
  have hpoint (phi : ℝ) :
      (∫ theta in Set.Ioc (0:ℝ) (2*Real.pi),
        SecondEnergy.logKernel
          (MoEnergyAmend.atomCurve n x rho (Sum.inl i) theta)
          (MoEnergyAmend.atomCurve n x rho (Sum.inr j) phi)) =
        (2*Real.pi) * Real.log (max rho |(x i)^2 - arcPoint j phi|) := by
    have h := normalized_circle_log_max (((x i)^2 : ℝ) : ℂ)
      ((arcPoint j phi : ℝ) : ℂ) rho hrho
    rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)] at h
    have hnorm : ‖((((x i)^2 : ℝ) : ℂ) - ((arcPoint j phi : ℝ) : ℂ))‖ =
        |(x i)^2 - arcPoint j phi| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm] at h
    have hm := congrArg (fun z : ℝ => (2*Real.pi)*z) h
    simpa only [MoEnergyAmend.atomCurve, Sum.elim_inl, Sum.elim_inr,
      SecondEnergy.logKernel, arcPoint, Complex.ofReal_pow,
      mul_inv_cancel₀ hpi, one_mul, ← mul_assoc] using hm
  simp_rw [hpoint]
  rw [MeasureTheory.integral_const_mul]
  field_simp [hpi]
  <;> ring

/-- Once the explicit clipped-arc estimate is supplied, it gives the exact
per-arc smoothing input used by the H1 assembly. -/
theorem arcwise_smoothing_of_clipped_bound
    (hclip : ∀ n : ℕ, 0 < n → ∀ c : ℝ, ∀ j : Fin 10,
      clippedMean j c (H1ActualBlocks.radius n) ≤
        H1ActualPotential.arcPotential j c +
          (3 / (8*(n:ℝ))) / MoEnergyAmend.comparisonRadius j) :
    CLOSE07Arcwise.ArcwiseSmoothing := by
  filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with n hn
  intro x hx hd i j
  have hnpos : 0 < n := by omega
  have hnreal : (0:ℝ) < n := by exact_mod_cast hnpos
  have hrho : 0 < H1ActualBlocks.radius n := by
    unfold H1ActualBlocks.radius
    positivity
  rw [actual_pair_eq_clippedMean n x _ hrho i j]
  exact hclip n hnpos ((x i)^2) j

/-- The sharper square-root clipped estimate from the paper is sufficient
for the rational `3/(8 n r_j)` budget. Its analytic proof remains a premise.
-/
theorem arcwise_smoothing_of_sqrt_clipped_bound
    (hclip : ∀ n : ℕ, 0 < n → ∀ c : ℝ, ∀ j : Fin 10,
      clippedMean j c (H1ActualBlocks.radius n) ≤
        H1ActualPotential.arcPotential j c +
          (2 * Real.sqrt (2 * H1ActualBlocks.radius n)) /
            MoEnergyAmend.comparisonRadius j) :
    CLOSE07Arcwise.ArcwiseSmoothing := by
  apply arcwise_smoothing_of_clipped_bound
  intro n hn c j
  have hnreal : (0:ℝ) < n := by exact_mod_cast hn
  have hK : (0:ℝ) < 8*(n:ℝ) := by positivity
  have hrad : 0 < MoEnergyAmend.comparisonRadius j :=
    FirstEnergy.comparisonRadius_pos j
  have hrhoeq : H1ActualBlocks.radius n = ((8*(n:ℝ))⁻¹)^2 := by
    unfold H1ActualBlocks.radius
    rw [inv_pow]
  have hsqrt : Real.sqrt (H1ActualBlocks.radius n) = (8*(n:ℝ))⁻¹ := by
    rw [hrhoeq, Real.sqrt_sq_eq_abs, abs_of_pos (inv_pos.mpr hK)]
  have hsq : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have hsnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hroot : 2 * Real.sqrt 2 ≤ (3:ℝ) := by nlinarith
  have herr : (2 * Real.sqrt (2 * H1ActualBlocks.radius n)) /
      MoEnergyAmend.comparisonRadius j ≤
        (3 / (8*(n:ℝ))) / MoEnergyAmend.comparisonRadius j := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), hsqrt]
    apply div_le_div_of_nonneg_right _ (le_of_lt hrad)
    have hm := mul_le_mul_of_nonneg_right hroot (inv_nonneg.mpr (le_of_lt hK))
    simpa only [div_eq_mul_inv, mul_assoc] using hm
  exact (hclip n hn c j).trans (by linarith)

end
end KTheta.CLOSE07Cross
