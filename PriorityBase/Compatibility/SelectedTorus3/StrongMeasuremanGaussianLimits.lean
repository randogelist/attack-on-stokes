import StrongMeasuremanGaussianCoefficients
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Gaussian.Basic

/-! A scalar linear observation of the torus series has the centered Gaussian
law with the sum of its Fourier variances. -/

namespace StrongMeasureman.TorusGaussian
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

noncomputable section

def squareVariance (x : ℝ) : ℝ≥0 := ⟨x^2, sq_nonneg x⟩

private theorem scale_standard_normal (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun x : ℝ => Real.sqrt v * x) = gaussianReal 0 v := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (Real.sq_sqrt v.property)

private theorem finite_gaussian_sum (w : Index → ℝ) (s : Finset Index) :
    standardLaw.map (∑ j ∈ s, fun ω : Sample => w j * ω j) =
      gaussianReal 0 (∑ j ∈ s, squareVariance (w j)) := by
  classical
  let X := fun j (ω : Sample) => w j * ω j
  have hm (j) : Measurable (X j) := measurable_const.mul (measurable_pi_apply j)
  have hi : iIndepFun X standardLaw :=
    iIndepFun_infinitePi (fun _ => measurable_const.mul measurable_id')
  have hj (j) : standardLaw.map (X j) = gaussianReal 0 (squareVariance (w j)) := by
    change standardLaw.map ((w j * ·) ∘ (fun ω : Sample => ω j)) = _
    have hscale : Measurable (fun x : ℝ => w j * x) := measurable_const.mul measurable_id
    rw [← Measure.map_map hscale (measurable_pi_apply j),
      show standardLaw.map (fun ω : Sample => ω j) = gaussianReal 0 1 from
        Measure.infinitePi_map_eval _ _, gaussianReal_map_const_mul, mul_zero, mul_one]
    rfl
  change standardLaw.map (∑ j ∈ s, X j) = _
  induction s using Finset.induction_on with
  | empty => simp [gaussianReal_zero_var, Pi.zero_def, Measure.map_const]
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
    simpa using gaussianReal_add_gaussianReal_of_indepFun
      ((hi.indepFun_finsetSum_of_notMem hm hjs).symm) (hj j) ih

/-- Identify the distribution of a scalar observation by coupling the finite
Gaussian sums in law to multiples of one standard normal. -/
theorem map_of_ae_hasSum_weighted_normals (w : Index → ℝ)
    (hw : Summable (fun j => squareVariance (w j))) (Y : Sample → ℝ) (hY : Measurable Y)
    (hs : ∀ᵐ ω ∂standardLaw, HasSum (fun j => w j * ω j) (Y ω)) :
    standardLaw.map Y = gaussianReal 0 (∑' j, squareVariance (w j)) := by
  classical
  let V := fun s : Finset Index => ∑ j ∈ s, squareVariance (w j)
  let v := ∑' j, squareVariance (w j)
  let X := fun s : Finset Index => ∑ j ∈ s, fun ω : Sample => w j * ω j
  have hm (s) : Measurable (X s) := by
    change Measurable (fun ω => (∑ j ∈ s, fun ω : Sample => w j * ω j) ω)
    simp only [Finset.sum_apply]
    fun_prop
  have h₁ : TendstoInDistribution X atTop Y (fun _ => standardLaw) standardLaw :=
    tendstoInDistribution_of_ae_tendsto (fun s => (hm s).aemeasurable) hY.aemeasurable
      (hs.mono fun ω hω => by simpa [X, HasSum, Finset.sum_apply] using hω)
  have hV : Tendsto V atTop (𝓝 v) := hw.hasSum
  let Z := fun (s : Finset Index) (x : ℝ) => Real.sqrt (V s) * x
  let z := fun x : ℝ => Real.sqrt v * x
  have h₂ : TendstoInDistribution Z atTop z (fun _ => gaussianReal 0 1) (gaussianReal 0 1) :=
    tendstoInDistribution_of_ae_tendsto (fun _ => (measurable_const.mul measurable_id).aemeasurable)
      (measurable_const.mul measurable_id).aemeasurable (ae_of_all _ fun x =>
        ((Real.continuous_sqrt.continuousAt.tendsto.comp
          (NNReal.continuous_coe.continuousAt.tendsto.comp hV)).mul_const x))
  have hsame (s) : standardLaw.map (X s) = (gaussianReal 0 1).map (Z s) :=
    (finite_gaussian_sum w s).trans (scale_standard_normal (V s)).symm
  have h₃ : TendstoInDistribution X atTop z (fun _ => standardLaw) (gaussianReal 0 1) := by
    refine ⟨fun s => (hm s).aemeasurable, h₂.aemeasurable_limit, ?_⟩
    apply h₂.tendsto.congr'
    exact .of_forall fun s => Subtype.ext (hsame s).symm
  exact (tendstoInDistribution_unique X h₁ h₃).trans (scale_standard_normal v)

end
end StrongMeasureman.TorusGaussian
