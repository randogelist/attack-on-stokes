import StrongMeasuremanSynthesis
import StrongMeasuremanGaussianModes
import StrongMeasuremanGaussianDecay
import StrongMeasuremanCylinderMass
import StrongMeasuremanGaussianLimits
import StrongMeasuremanGaussianReadout

/-! The fixed Gaussian on real, smooth solenoidal fields on the unit torus,
and the physical Galerkin budget of a draw from that law. -/

namespace StrongMeasureman.TorusGaussian

open Filter MeasureTheory Measureman ModifiedNSE TorusModes ProbabilityTheory AttackOnStokes.XRegular
open MethbokeAddon.EhrenfestObstruction
open scoped ENNReal Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

local instance : MeasurableSpace (periodicSmoothData 3) := borel _
local instance : BorelSpace (periodicSmoothData 3) := ⟨rfl⟩

/-- Sum the independent real sine/cosine coefficients in the smooth topology. -/
def synthesis : Sample → periodicSmoothData 3 :=
  periodicSeries gaussianMode (fun ω j => coefficient j ω)

theorem measurable_synthesis : Measurable synthesis :=
  measurable_periodicSeries _ _ measurable_coefficient

/-- Weighted absolute summability controls the physical field, the lift and
all jets of the actual periodic smooth code. -/
theorem summable_modes_of_sobolev_abs (a : Index → ℝ)
    (ha : ∀ n : ℕ, Summable (fun j : Index =>
      (1 + 4 * Real.pi ^ 2 * normSq j.1.1) ^ n * |a j|)) :
    Summable (fun j => a j • gaussianMode j) := by
  let b := fun (n : ℕ) (j : Index) =>
    jetConstant n * ((1 + 4 * Real.pi ^ 2 * normSq j.1.1) ^ n * |a j|)
  have hfield (j : Index) (x : Periodic.Torus 3) :
      ‖a j • (gaussianMode j).val.1 x‖ ≤ b 0 j := by
    have h := ((gaussianMode j).val.1.norm_coe_le_norm x).trans (gaussianMode_sup_norm j)
    simpa [b, jetConstant, norm_smul, Real.norm_eq_abs, mul_comm] using
      (mul_le_mul_of_nonneg_left h (abs_nonneg (a j)))
  apply summable_periodicCode _ b (fun n => (ha n).mul_left (jetConstant n))
  · exact hfield
  · intro j x
    change ‖a j • (gaussianMode j).val.2.1 x‖ ≤ b 0 j
    rw [(gaussianMode j).property.2.1 x]
    exact hfield j _
  · intro n j x
    change ‖a j • (gaussianMode j).val.2.2 n x‖ ≤ b n j
    simpa [norm_smul, Real.norm_eq_abs, b, mul_comm, mul_left_comm, mul_assoc] using
      (mul_le_mul_of_nonneg_left (gaussianMode_jet_norm n j x) (abs_nonneg (a j)))

/-- The series converges to the sampled smooth field, simultaneously for
all derivative orders on a single full-measure set. -/
theorem ae_hasSum_synthesis :
    ∀ᵐ ω ∂standardLaw, HasSum (fun j => coefficient j ω • gaussianMode j) (synthesis ω) :=
  ae_all_sobolev_abs.mono fun _ hω => (summable_modes_of_sobolev_abs _ hω).hasSum

def fieldLaw : Measure (periodicSmoothData 3) := standardLaw.map synthesis

instance isProbabilityMeasure_fieldLaw : IsProbabilityMeasure fieldLaw :=
  Measure.isProbabilityMeasure_map measurable_synthesis.aemeasurable

/-- The standard deviation of each term observed by a continuous linear functional. -/
def dualWeight (L : periodicSmoothData 3 →L[ℝ] ℝ) (j : Index) : ℝ :=
  sigma j.1.1 * L (gaussianMode j)

private theorem summable_dual_variances (L : periodicSmoothData 3 →L[ℝ] ℝ) :
    Summable (fun j => squareVariance (dualWeight L j)) := by
  have hσ := summable_modes_of_sobolev_abs (fun j => sigma j.1.1) (fun n => by
    simpa [sigma, abs_of_pos (Real.exp_pos _)] using summable_sobolev_sigma n)
  have hw : Summable (dualWeight L) := by
    change Summable (fun j => sigma j.1.1 * L (gaussianMode j))
    simpa [map_smul] using hσ.mapL L
  have ha := hw.abs
  apply NNReal.summable_coe.mp
  refine Summable.of_nonneg_of_le (fun j => sq_nonneg (dualWeight L j)) ?_
    (ha.mul_left (∑' i, |dualWeight L i|))
  intro j
  change (dualWeight L j) ^ 2 ≤ (∑' i, |dualWeight L i|) * |dualWeight L j|
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (ha.le_tsum j (fun i _ => abs_nonneg _)) (abs_nonneg _)

/-- Every continuous real linear observation of the smooth-field law is
centered Gaussian, with its variance given by the Fourier series. -/
theorem map_dual_fieldLaw (L : periodicSmoothData 3 →L[ℝ] ℝ) :
    fieldLaw.map L = gaussianReal 0 (∑' j, squareVariance (dualWeight L j)) := by
  rw [fieldLaw, Measure.map_map L.continuous.measurable measurable_synthesis]
  apply map_of_ae_hasSum_weighted_normals _ (summable_dual_variances L) _
    (L.continuous.measurable.comp measurable_synthesis)
  filter_upwards [ae_hasSum_synthesis] with ω hω
  simpa [coefficient, dualWeight, map_smul, mul_left_comm, mul_assoc, mul_comm] using hω.mapL L

instance isGaussian_fieldLaw : IsGaussian fieldLaw :=
  isGaussian_of_map_eq_gaussianReal fun L => ⟨0, _, map_dual_fieldLaw L⟩

theorem fieldLaw_joint_fourierReadouts :
    fieldLaw.map (fun a j => fourierReadout j a) =
      standardLaw.map (fun ω j => coefficient j ω) :=
  map_all_fourierReadouts synthesis measurable_synthesis ae_hasSum_synthesis

theorem fieldLaw_fourier_covariance (j k : Index) :
    cov[fourierReadout j, fourierReadout k; fieldLaw] =
      if j = k then Real.exp (-2 * normSq j.1.1) else 0 :=
  covariance_fourierReadouts synthesis measurable_synthesis ae_hasSum_synthesis j k

/-- The native smooth datum is the periodic lift of this draw's own field. -/
def datum (ω : Sample) : SmoothDatum := periodicCodeDatum (synthesis ω)

theorem datum_apply (ω : Sample) (x : TorusModes.Vector) :
    (datum ω).val x = (synthesis ω).val.1 (Periodic.quotientPoint x) := rfl

theorem measurable_budgetAction (ν : ℝ) (hν : 0 < ν) (n : ℕ) :
    Measurable (torusBudgetAction ν hν n ∘ datum) :=
  measurable_sample_periodicCodeBudgetAction _ measurable_synthesis ν hν n

theorem measurable_budget (ν : ℝ) (hν : 0 < ν) :
    Measurable (fun ω => ⨆ n, torusBudgetAction ν hν n (datum ω)) :=
  Measurable.iSup (measurable_budgetAction ν hν)

theorem measurableSet_budgetSection (ν : ℝ) (hν : 0 < ν) (M : ℕ) :
    MeasurableSet {ω | (⨆ n, torusBudgetAction ν hν n (datum ω)) ≤ (M : ℝ≥0∞)} :=
  measurableSet_le (measurable_budget ν hν) measurable_const

/-- The completed-law probability of a trace event is exactly the probability
of the original sample admitting a representative with that same trace. -/
theorem fieldLaw_traceEvent {G : Type*} (trace : G → SmoothDatum)
    (htrace : NullMeasurableSet (torusTraceEvent trace periodicCodeDatum) fieldLaw) :
    fieldLaw (torusTraceEvent trace periodicCodeDatum) =
      standardLaw (torusTraceEvent trace datum) :=
  Measure.map_apply₀ measurable_synthesis.aemeasurable htrace

/-- On the fixed Fourier sampler, the remaining budget estimate can be
tested at arbitrarily late finite cutoffs with the projected QFB horizon. -/
theorem regular_ae_iff_frequently_small_prefix (ν : ℝ) (hν : 0 < ν) :
    (∀ᵐ ω ∂standardLaw, Regular3 ν (datum ω).val) ↔
      ∀ ε : ℝ, 0 < ε → ∃ M, ∃ᶠ n in atTop,
        cutoffTailMass standardLaw (fun j => prefixBudgetAction ν hν j ∘ datum) M n < ε :=
  torus_regular_ae_iff_frequently_small_prefix standardLaw ν hν datum (measurable_budgetAction ν hν)

/-- For the fixed smooth-field law the two outstanding physical inputs are
small tails at arbitrarily late cutoffs and admission of the original trace
for almost every ordinarily regular datum. -/
theorem fieldLaw_admission_iff {G : Type*} (ν : ℝ) (hν : 0 < ν) (trace : G → SmoothDatum)
    (hsound : ∀ g, Regular3 ν (trace g).val)
    (htrace : NullMeasurableSet (torusTraceEvent trace periodicCodeDatum) fieldLaw) :
    fieldLaw (torusTraceEvent trace periodicCodeDatum) = 1 ↔
      (∀ ε : ℝ, 0 < ε → ∃ M, ∃ᶠ n in atTop, cutoffTailMass fieldLaw
        (fun j => prefixBudgetAction ν hν j ∘ periodicCodeDatum) M n < ε) ∧
      fieldLaw ({z | Regular3 ν (periodicCodeDatum z).val} \ torusTraceEvent trace periodicCodeDatum) = 0 := by
  have hB := measurable_periodicCodeBudgetAction ν hν
  rw [torus_admission_iff_tight_and_null_gap fieldLaw ν hν periodicCodeDatum trace hsound hB htrace,
    ← torus_regular_ae_iff_tight_subsequence fieldLaw ν hν periodicCodeDatum hB,
    torus_regular_ae_iff_frequently_small_prefix fieldLaw ν hν periodicCodeDatum hB]

end
end StrongMeasureman.TorusGaussian
