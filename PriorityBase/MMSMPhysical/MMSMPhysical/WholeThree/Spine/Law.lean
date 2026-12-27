import MMSMPhysical.WholeThree.Spine.Operator

/-! Transport the registered periodic Gaussian by a fixed dense-range map.
The two samples live on the same product probability space. -/

noncomputable section
open BTierLeanTreeMirror MeasureTheory StrongMeasureman.TorusGaussian
open StrongMeasureman.TorusModes
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.WholeThree
open CXCore

def fixed : FixedLaw (Data threeWhole) :=
  TorusThree.Fourier.fixed.mapDense operator operator_dense

def draw : Sample → Data threeWhole := operator ∘ TorusThree.Fourier.draw

theorem measurable_draw : Measurable draw :=
  operator.continuous.measurable.comp TorusThree.Fourier.measurable_draw

theorem fixed_eq_map : fixed.μ = TorusThree.Fourier.fixed.μ.map operator := rfl

theorem fixed_eq_pushforward : fixed.μ = standardLaw.map draw := by
  rw [fixed_eq_map, TorusThree.Fourier.fixed_eq_pushforward]
  exact Measure.map_map (μ := standardLaw) operator.continuous.measurable
    TorusThree.Fourier.measurable_draw

/-- The same random coefficients drive both physical data. -/
theorem draw_series : ∀ᵐ ω ∂standardLaw,
    HasSum (fun j => coefficient j ω • operator (TorusThree.Fourier.readData (gaussianMode j)))
      (draw ω) := by
  filter_upwards [TorusThree.Fourier.draw_series] with ω h
  simpa only [draw, Function.comp_apply, map_smul] using h.mapL operator

/-- A single law family for the original all-cases CX. The two 3D cells
use the coupled samples. All other cells keep the native rapid sampler. -/
def coupledLaws : Laws := by
  classical
  exact Function.update (Function.update (laws freeSampler) threeTorus
    TorusThree.Fourier.fixed) threeWhole fixed

theorem law_whole : law coupledLaws threeWhole = fixed.μ := by
  classical
  simp [law, coupledLaws]

theorem law_torus : law coupledLaws threeTorus = TorusThree.Fourier.fixed.μ := by
  classical
  have h : threeTorus ≠ threeWhole := by
    intro he
    have hs := congrArg Prod.snd he
    cases hs
  simp [law, coupledLaws, Function.update_of_ne h]

end MMSMPhysical.WholeThree
end
