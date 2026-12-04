import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.dependencies.MMObjects
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E6_Exceptions.TraceExceptions
import StrongMeasuremanProbability

/-! E6 applies at a fixed case and viscosity. Both exceptional sets are measured
under the same probability law. -/

open MeasureTheory Set
set_option autoImplicit false

namespace StrongMeasureman.AllDimensions

theorem sparse_exceptions {D : Type} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : Model D)
    (h : FrontierAt μ M) :
    μ M.regularᶜ = 0 ∧ μ (M.regular \ M.admitted) = 0 := by
  obtain ⟨hA, hs, hfull⟩ := h
  have full : (measureNullIdeal μ).Conull M.admitted := (prob_compl_eq_zero_iff hA).2 hfull
  exact exceptions_of_conull_trace (measureNullIdeal μ) M.trace M.regular
    (fun w => hs ⟨w, rfl⟩) full

end StrongMeasureman.AllDimensions
