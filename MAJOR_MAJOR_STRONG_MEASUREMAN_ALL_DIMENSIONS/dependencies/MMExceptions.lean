import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.dependencies.MMFrontier

/-! B-Tier candidate · stage 6 · node 17 · uncompiled.
Apply pointwise to a case and viscosity from FrontierSchema. Nullity does
not preclude a witness and gives no common exceptional set across viscosities.
-/

open MeasureTheory Set
set_option autoImplicit false

namespace StrongMeasureman.AllDimensions

theorem sparse_exceptions {D : Type} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : Model D)
    (h : FrontierAt μ M) :
    μ M.regularᶜ = 0 ∧ μ (M.regular \ M.admitted) = 0 := by
  obtain ⟨hA, hs, hfull⟩ := h
  have hz : μ M.admittedᶜ = 0 := by
    rw [measure_compl hA (measure_ne_top μ _), measure_univ, hfull]
    simp
  constructor
  · refine measure_mono_null ?_ hz
    intro a ha hadm
    exact ha (hs hadm)
  · refine measure_mono_null ?_ hz
    intro a ha
    exact ha.2

end StrongMeasureman.AllDimensions
