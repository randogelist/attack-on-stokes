import MMSMPhysical.LocalNative.Deterministic.PW.Spine.InitialTransform

/-! P11 and P20. Both assertions are independent of any trajectory. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology InnerProductSpace FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open CXCore
variable {d : ℕ}

open AttackOnStokes.Bridges.D2_TORUS in
private theorem scalar_zero (b : Mode d → ℂ) (h0 : b 0 = 0) :
    (∫ x : Periodic.Torus d, (PhysicalFourierSynthesis.scalar b x).re) = 0 := by
  by_cases hb : Summable (fun k => ‖b k‖)
  · have he : PhysicalFourierSynthesis.scalar b = ⇑(AttackOnStokes.Bridges.D2_TORUS.wave b) :=
      funext fun x => (wave_apply hb x).symm
    rw [he]
    let F := AttackOnStokes.Bridges.D2_TORUS.wave b
    have hi : Integrable (⇑F) volume :=
      F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hv : (volume : Measure (Periodic.Torus d)) =
        Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
      have hc : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
        simpa only [ENNReal.ofReal_one, one_smul] using
          (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
      change Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)) = _
      rw [hc]
    have hz : (∫ x, F x) = 0 := by
      have h : UnitAddTorus.mFourierCoeff F 0 = 0 := (coefficient_wave hb 0).trans h0
      change (∫ x, UnitAddTorus.mFourier (-(0 : Mode d)) x • F x ∂Measure.pi
        (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle))) = 0 at h
      rw [← hv] at h
      simp [UnitAddTorus.mFourier_zero] at h
      exact h
    change (∫ x, Complex.reCLM (F x)) = 0
    rw [Complex.reCLM.integral_comp_comm hi, hz, map_zero]
  · have he (x : Periodic.Torus d) : PhysicalFourierSynthesis.scalar b x = 0 := by
      apply tsum_eq_zero_of_not_summable
      intro h
      apply hb
      simpa only [norm_mul, UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod,
        fourier_apply, Circle.norm_coe, Finset.prod_const_one, one_mul] using h.norm
    simp [he]

/-- The zero multiplier fixes the pressure gauge even before imposing a core bound. -/
theorem torusMean (v : Physical.Field d) : (∫ x, torusPressure v x) = 0 := by
  unfold torusPressure
  apply scalar_zero
  simp

namespace Solenoidal
open Real VectorFourier PressureSpatial Cycles
local notation "X" => Euclidean.Space d

-- The native directional lemma is private in WholeSlices. Use the same
-- integral differentiation argument here for each velocity component.
theorem directional {f : X → ℂ} (hf : Integrable f)
    (hf₁ : Integrable (fun k => ‖k‖ * ‖f k‖)) (x a : X) :
    fderiv ℝ (𝓕⁻ f) x a = 𝓕⁻ (symbol a f) x := by
  let L := innerSL ℝ (E := X)
  let D := fourierSMulRight L f
  have hD : Integrable D := by
    refine (hf₁.const_mul (2 * Real.pi * ‖L‖)).mono' hf.aestronglyMeasurable.fourierSMulRight ?_
    filter_upwards with k
    simpa [D, mul_assoc] using norm_fourierSMulRight_le L f k
  have hd := (hasFDerivAt_fourier hf hf₁ (-x)).comp x (hasFDerivAt_id x).neg
  have he : (𝓕⁻ f) = 𝓕 f ∘ Neg.neg := funext (fourierInv_eq_fourier_neg f)
  rw [he]
  have hder := congrArg (fun M : X →L[ℝ] ℂ => M a) hd.fderiv
  change _ = (𝓕 D) (-x) (-a) at hder
  rw [hder, fourier_continuousLinearMap_apply hD, fourierInv_eq_fourier_neg]
  apply congrArg (fun g : X → ℂ => 𝓕 g (-x))
  funext k
  simp only [symbol, D, L, fourierSMulRight_apply, innerSL_apply_apply ℝ, inner_neg_right,
    inner_smul_right, real_inner_comm k a, smul_eq_mul, Complex.real_smul, Complex.ofReal_neg,
    Complex.ofReal_mul]
  push_cast
  ring

private theorem mode_int (hd : 2 ≤ d) {z : (angular d).X} (hz : z ∈ (angular d).smoothCore)
    (i : Fin d) : Integrable (raw z i) := by
  apply (integrable_norm_iff (raw_meas z i).aestronglyMeasurable).mp
  have h := coeff_moments hd hz i 0
  simp only [pow_zero, one_mul] at h
  exact h

private theorem first_int (hd : 2 ≤ d) {z : (angular d).X} (hz : z ∈ (angular d).smoothCore)
    (i : Fin d) : Integrable (fun k : X => ‖k‖ * ‖raw z i k‖) := by
  have h := coeff_moments hd hz i 1
  simp only [pow_one] at h
  exact h

private theorem diag_int (hd : 2 ≤ d) {z : (angular d).X} (hz : z ∈ (angular d).smoothCore)
    (i : Fin d) : Integrable (symbol (Euclidean.basis i) (raw z i)) := by
  let a := Euclidean.basis i
  have hs : Continuous (fun k : X =>
      (inner ℝ a ((2 * Real.pi) • k) : ℂ) * Complex.I) := by fun_prop
  have hm : AEStronglyMeasurable (symbol a (raw z i)) volume :=
    hs.aestronglyMeasurable.mul (raw_meas z i).aestronglyMeasurable
  apply ((first_int hd hz i).const_mul (‖a‖ * ‖2 * Real.pi‖)).mono' hm
  filter_upwards with k
  change ‖((inner ℝ a ((2 * Real.pi) • k) : ℂ) * Complex.I) * raw z i k‖ ≤
    ‖a‖ * ‖2 * Real.pi‖ * (‖k‖ * ‖raw z i k‖)
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  have hi := norm_inner_le_norm (𝕜 := ℝ) a ((2 * Real.pi) • k)
  rw [norm_smul] at hi
  exact (mul_le_mul_of_nonneg_right hi (norm_nonneg (raw z i k))).trans_eq (by ring)

private theorem diag_zero {z : (angular d).X} (hz : z ∈ (angular d).smoothCore) :
    ∀ᵐ k : X ∂volume, ∑ i, symbol (Euclidean.basis i) (raw z i) k = 0 := by
  filter_upwards [(Cycles.admissible hz).2, field_ae z] with k hk he
  change (∑ i, (k i : ℂ) * Cycles.field z i k) = 0 at hk
  calc
    _ = (((2 * π : ℝ) : ℂ) * Complex.I) * (∑ i, (k i : ℂ) * Cycles.field z i k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [symbol, Euclidean.basis, EuclideanSpace.inner_single_left, map_one,
        one_mul, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, he i]
      ring
    _ = 0 := by rw [hk, mul_zero]

theorem smooth (hd : 2 ≤ d) {z : (angular d).X} (hz : z ∈ (angular d).smoothCore) :
    ContDiff ℝ ∞ (wholeVelocity z) := by
  apply (contDiff_piLp 2).2
  intro i
  exact Complex.reCLM.contDiff.comp
    (PressureSpatial.inverse_smooth (f := raw z i) (coeff_moments hd hz i))

theorem div (hd : 2 ≤ d) {z : (angular d).X} (hz : z ∈ (angular d).smoothCore) (x : X) :
    Euclidean.divergence (wholeVelocity z) x = 0 := by
  let F (i : Fin d) := symbol (Euclidean.basis i) (raw z i)
  have he (i : Fin d) : Euclidean.spatialDerivative (wholeVelocity z) i x i =
      (𝓕⁻ (F i) x).re := by
    let L : X →L[ℝ] ℝ := EuclideanSpace.proj i
    have hl := L.hasFDerivAt.comp x (((smooth hd hz).differentiable (by simp) x).hasFDerivAt)
    have hr := Complex.reCLM.hasFDerivAt.comp x
      (((PressureSpatial.inverse_smooth (f := raw z i)
        (coeff_moments hd hz i)).differentiable (by simp) x).hasFDerivAt)
    have ha := congrArg (fun A : X →L[ℝ] ℝ => A (Euclidean.basis i)) (hl.unique hr)
    change Euclidean.spatialDerivative (wholeVelocity z) i x i =
      (fderiv ℝ (𝓕⁻ (raw z i)) x (Euclidean.basis i)).re at ha
    rw [directional (mode_int hd hz i) (first_int hd hz i)] at ha
    exact ha
  have hsum : (∑ i, 𝓕⁻ (F i) x) = 0 := by
    simp_rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq]
    rw [← integral_finsetSum Finset.univ (fun i _ =>
      (Real.fourierIntegral_convergent_iff (-x)).2 (show Integrable (F i) from diag_int hd hz i))]
    apply integral_eq_zero_of_ae
    filter_upwards [diag_zero hz] with k hk
    rw [← Finset.smul_sum, show ∑ i, F i k = 0 from hk, smul_zero, Pi.zero_apply]
  unfold Euclidean.divergence
  simp_rw [he]
  rw [← Complex.re_sum, hsum, Complex.zero_re]

end Solenoidal

end MMSMPhysical.LocalNative.Deterministic.PW
end
