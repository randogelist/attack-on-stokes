import StrongMeasuremanAtlas

/-! Exact M7 readouts on every finite window of the homogeneous critical
three-torus model, with the same smallness threshold for all horizons. -/

namespace StrongMeasureman.Periodic

open AttackOnStokes AttackOnStokes.Bridges FourierTrace StokesSpectrum GraphData
open CriticalDuhamel
open scoped ENNReal Interval

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1200000

/-- The native three-dimensional product constant in homogeneous coordinates. -/
def uniformKappa (ν : ℝ) : ℝ :=
  NormalizedResponse.kappa ν (CriticalDuhamel.Periodic.productConstant 1 true)
    (CriticalDuhamel.Periodic.constant true ν)

theorem uniformKappa_nonneg (ν : ℝ) : 0 ≤ uniformKappa ν := by
  unfold uniformKappa NormalizedResponse.kappa NormalizedResponse.scale
    CriticalDuhamel.Periodic.productConstant TensorReadout.tensorNorm
  exact mul_nonneg (mul_nonneg (le_max_of_le_left (norm_nonneg (SpatialTensor.Periodic.B 1 true)))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))) (sq_nonneg _)

variable {ν T : ℝ} (hT : 0 < T) (hν : 0 < ν)

/-- The heat embedding has only its initial-data component in the weighted
Hilbert coordinates. -/
theorem norm_heat (a : H model) : ‖heat (T := T) hν a‖ = ‖a‖ := by
  change ‖(ResponseCoordinates.coordinates (T := T) model hν).symm (a, 0)‖ = ‖a‖
  rw [ResponseCoordinates.inverse_apply, smul_zero]
  simp

/-- The signed product appearing in the M7 graph has the same bound on each
finite window. The sign and the forcing coordinates are those of the native
Duhamel estimate. -/
theorem norm_product_le (x z : Window T) :
    ‖product hT hν x z‖ ≤ uniformKappa ν * ‖x‖ * ‖z‖ := by
  let S := ResponseCoordinates.coordinates (T := T) model hν
  let E := CriticalDuhamel.Periodic.embedding 1 true hT hν
  have hc : 0 ≤ CriticalDuhamel.Periodic.constant true ν := by
    unfold CriticalDuhamel.Periodic.constant
    positivity
  let B := CriticalDuhamel.Periodic.convection 1 true
  let ctx := CriticalDuhamel.Periodic.domain 1 true hT hν
  have native := (CriticalDuhamel.Periodic.native_conclusion 1 true hT hν).2.1
  have eqn : ctx.duhamel x z = product hT hν x z := by
    change ctx.duhamel x z = -(S.symm (0, NormalizedResponse.force model E hc B x z))
    exact (native.2.2 x z).trans (congrArg Neg.neg (DomainResponse.calibrated model E hc B x z))
  rw [← eqn]
  exact (native.1.1 x z).2

/-- The zero chart uses the actual signed product and identity response. -/
def zeroChart (smoothData : H model → Prop) (smoothRef : Window T → Prop)
    (ha : smoothData 0) (hu : smoothRef 0) :
    GGHReferenceChart (product hT hν) trace smoothData smoothRef where
  reference := 0
  reference_smooth := hu
  center_smooth := ha
  response := ContinuousLinearMap.id ℝ _
  product := product hT hν
  beta := uniformKappa ν
  beta_nonneg := uniformKappa_nonneg ν
  right_inverse e := by simp [gghLinearized]
  product_calibration _ _ := rfl
  product_bound := norm_product_le hT hν

/-- A single datum in the critical norm sector has an M7 representative
with its original readout on every positive finite horizon. -/
theorem small_admission_all_windows (smoothData : H model → Prop)
    (smoothRef : (T : ℝ) → Window T → Prop) (hd : smoothData 0)
    (hu : ∀ T : ℝ, 0 < T → smoothRef T 0) (a : H model)
    (ha : 4 * uniformKappa ν * ‖a‖ < 1) (T : ℝ) (hT : 0 < T) :
    ∃ w : GGHRegularRepresentative (product hT hν) (heat hν) trace smoothData (smoothRef T),
      w.chart = zeroChart hT hν smoothData (smoothRef T) hd (hu T hT) ∧
      w.correction = a ∧ w.readout = a := by
  let c := zeroChart hT hν smoothData (smoothRef T) hd (hu T hT)
  have hadm : StrictCriticalAdmission c.beta
      ‖c.response (heat hν (trace c.reference + a) -
        criticalDuhamelGraph (product hT hν) c.reference)‖ := by
    change StrictCriticalAdmission (uniformKappa ν)
      ‖heat (T := T) hν (0 + a) - criticalDuhamelGraph (product hT hν) 0‖
    simpa [criticalDuhamelGraph, norm_heat, StrictCriticalAdmission, criticalResponseGauge,
      uniformKappa_nonneg] using ha
  exact ⟨⟨c, a, hadm⟩, rfl, rfl, zero_add a⟩

/-- A positive radius that satisfies the strict admission test even if the
chosen product bound vanishes. -/
theorem exists_uniform_admission_radius (ν : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : H model, ‖a‖ < r → 4 * uniformKappa ν * ‖a‖ < 1 := by
  have hκ := uniformKappa_nonneg ν
  have hp : 0 < 4 * uniformKappa ν + 1 := by positivity
  refine ⟨1 / (4 * uniformKappa ν + 1), one_div_pos.mpr hp, ?_⟩
  intro a ha
  have hb := (lt_div_iff₀ hp).mp ha
  nlinarith only [hb, norm_nonneg a]

/-- The uniform admission inequality defines an open set of positive mass for
any full-support law on a smooth data space whose continuous critical trace
map takes the value zero. Every datum in this set satisfies
`small_admission_all_windows` with the same set of windows. -/
theorem small_sector_open_pos {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : MeasureTheory.Measure S) [μ.IsOpenPosMeasure] (ν : ℝ)
    (datum : S → H model) (hcont : Continuous datum) (s₀ : S) (hz : datum s₀ = 0) :
    IsOpen {s : S | 4 * uniformKappa ν * ‖datum s‖ < 1} ∧
      0 < μ {s : S | 4 * uniformKappa ν * ‖datum s‖ < 1} := by
  let U := {s : S | 4 * uniformKappa ν * ‖datum s‖ < 1}
  have hopen : IsOpen U := isOpen_lt (continuous_const.mul hcont.norm) continuous_const
  have hmem : s₀ ∈ U := by simp [U, hz]
  exact ⟨hopen, hopen.measure_pos μ ⟨s₀, hmem⟩⟩

#print axioms small_sector_open_pos
#print axioms norm_heat
#print axioms norm_product_le
#print axioms small_admission_all_windows
#print axioms exists_uniform_admission_radius

end
end StrongMeasureman.Periodic
