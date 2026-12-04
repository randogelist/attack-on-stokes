import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E1_Sections.FiniteTraceCore
import StrongMeasuremanWindowSets

/-! E1. Index m denotes horizon m+1 and k denotes paper budget k+2.
The set-valued interface presents the finite witness budgets as increasing trace images. -/

open Set
set_option autoImplicit false

namespace StrongMeasureman.AllDimensions

variable {D : Type} (W : Windows.{0,0} D)

abbrev Cost := TraceSections.Cost W

def finiteTraces (c : Cost W) (m k : ℕ) : Set D := TraceSections.within W c m k

theorem finiteTraces_mono (c : Cost W) (m : ℕ) : Monotone (finiteTraces W c m) :=
  fun _ _ hij _ h => TraceSections.mono W c m hij h

/-- Any cofinal choice of budgets contains the trace of each admitted witness. -/
theorem finiteTraces_exhaust_cofinal (c : Cost W) (m : ℕ) {I : Type _}
    (budget : I → Nat) (cofinal : ∀ k, ∃ i, k ≤ budget i) :
    (⋃ i, finiteTraces W c m (budget i)) = W.admitted m := by
  apply Set.ext
  intro a
  constructor
  · intro ⟨_, ⟨i, rfl⟩, w, hw, _⟩
    exact ⟨w, hw⟩
  · intro ha
    obtain ⟨w, _, succeeds⟩ := TraceSections.least_cost W c m ha
    obtain ⟨i, hi⟩ := cofinal (c m w)
    exact ⟨_, ⟨i, rfl⟩, (succeeds _).mpr hi⟩

theorem finiteTraces_exhaust (c : Cost W) (m : ℕ) :
    (⋃ k, finiteTraces W c m k) = W.admitted m :=
  finiteTraces_exhaust_cofinal W c m id (fun k => ⟨k, Nat.le_refl k⟩)

/-- The successful budgets of an admitted datum start at the cost of an actual witness. -/
theorem finiteTraces_least_cost (c : Cost W) (m : ℕ) {a : D} (ha : a ∈ W.admitted m) :
    ∃ w, W.trace m w = a ∧ ∀ k, a ∈ finiteTraces W c m k ↔ c m w ≤ k :=
  TraceSections.least_cost W c m ha

end StrongMeasureman.AllDimensions
