import MMSMPhysical.TorusThree.Spine.Readout
import StrongMeasuremanFourierDensity
import StrongMeasuremanGaussianSupport

/-! The T³ law is the original Gaussian on the periodic smooth code,
pushed forward by the actual physical field. The independent real modes
and their variances are fixed before choosing viscosity. -/

noncomputable section
open MeasureTheory ProbabilityTheory Measureman StrongMeasureman.TorusGaussian
open StrongMeasureman.TorusModes
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TorusThree.Fourier
open CXCore

local instance : MeasurableSpace (periodicSmoothData 3) := borel _
local instance : BorelSpace (periodicSmoothData 3) := ⟨rfl⟩

def codeLaw : FixedLaw ↥(periodicSmoothData 3) where
  μ := fieldLaw
  prob := isProbabilityMeasure_fieldLaw
  borel := inferInstance
  gaussian := isGaussian_fieldLaw
  centered L := by
    have h : (∫ x, x ∂(fieldLaw.map L)) = 0 := by
      rw [map_dual_fieldLaw L, integral_id_gaussianReal]
    rw [integral_map_of_stronglyMeasurable L.continuous.measurable
      measurable_id'.stronglyMeasurable] at h
    exact h
  support := (isOpenPosMeasure_iff_dense_fourier_span synthesis measurable_synthesis
    ae_hasSum_synthesis).mpr dense_span_gaussianMode

def fixed : FixedLaw (Data threeTorus) :=
  codeLaw.mapDense readData readData_surjective.denseRange

def draw : Sample → Data threeTorus := readData ∘ synthesis

theorem measurable_draw : Measurable draw :=
  readData.continuous.measurable.comp measurable_synthesis

theorem fixed_eq_fieldLaw : fixed.μ = fieldLaw.map readData := rfl

theorem fixed_eq_pushforward : fixed.μ = standardLaw.map draw := by
  exact Measure.map_map (μ := standardLaw) readData.continuous.measurable measurable_synthesis

theorem draw_field (ω : Sample) :
    periodicInput (d := 3) (draw ω) = (synthesis ω).val.1 :=
  readData_field (synthesis ω)

/-- The series converges on physical data with the original coefficient scale. -/
theorem draw_series : ∀ᵐ ω ∂standardLaw,
    HasSum (fun j => coefficient j ω • readData (gaussianMode j)) (draw ω) := by
  filter_upwards [ae_hasSum_synthesis] with ω h
  simpa only [draw, Function.comp_apply, map_smul] using h.mapL readData

/-- Law equality also holds for any other realization of the same series. -/
theorem fixed_eq_of_series (X : Sample → Data threeTorus)
    (hX : ∀ᵐ ω ∂standardLaw,
      HasSum (fun j => coefficient j ω • readData (gaussianMode j)) (X ω)) :
    fixed.μ = standardLaw.map X := by
  letI : T2Space (Data threeTorus) := dataT2 threeTorus
  rw [fixed_eq_pushforward]
  exact Measure.map_congr ((draw_series.and hX).mono fun _ h => h.1.unique h.2)

end MMSMPhysical.TorusThree.Fourier
end
