import StrongMeasuremanSeriesCore
import StrongMeasuremanGaussianModes
import StrongMeasuremanGaussianDecay
import StrongMeasuremanGaussianLimits
import StrongMeasuremanGaussianReadout

/-! The fixed Gaussian on real, smooth solenoidal fields on the unit torus.
The law and its Fourier covariance are independent of any Galerkin budget. -/

namespace StrongMeasureman.TorusGaussian

open Filter MeasureTheory Measureman ModifiedNSE TorusModes ProbabilityTheory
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

end
end StrongMeasureman.TorusGaussian
