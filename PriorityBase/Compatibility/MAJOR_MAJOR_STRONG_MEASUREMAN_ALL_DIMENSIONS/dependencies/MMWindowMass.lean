import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.dependencies.MMSections
import StrongMeasuremanWindows
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.dependencies.MMObjects

/-! B-Tier candidate · stage 2 · nodes 06–08 · uncompiled.
Mass of the intersection is computed before any global realization claim.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace StrongMeasureman.AllDimensions

variable {D : Type} [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
variable (W : Windows.{0,0} D) (c : Cost W)

theorem window_mass
    (hS : ∀ m k, MeasurableSet (finiteTraces W c m k)) :
    μ (⋂ m, W.admitted m) = ⨅ m, ⨆ k, μ (finiteTraces W c m k) := by
  have hm (m : ℕ) : MeasurableSet (W.admitted m) := by
    rw [← finiteTraces_exhaust W c m]
    exact MeasurableSet.iUnion (hS m)
  have hmass (m : ℕ) : μ (W.admitted m) = ⨆ k, μ (finiteTraces W c m k) := by
    rw [← finiteTraces_exhaust W c m]
    apply Monotone.measure_iUnion
    exact finiteTraces_mono W c m
  rw [W.admitted_antitone.measure_iInter (fun m => (hm m).nullMeasurableSet)
    ⟨0, measure_ne_top μ _⟩]
  simp_rw [hmass]

/-- Exact native realization is sufficient for the weaker null-gap route. -/
theorem null_gap_of_realization (M : Model D) (R : W.Realization M.trace) :
    μ ((⋂ m, W.admitted m) \ M.admitted) = 0 := by
  unfold Model.admitted
  rw [W.range_global_eq_iInter R]
  simp

end StrongMeasureman.AllDimensions
