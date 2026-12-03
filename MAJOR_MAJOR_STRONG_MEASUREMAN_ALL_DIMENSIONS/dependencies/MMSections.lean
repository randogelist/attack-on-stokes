import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.dependencies.MMObjects
import StrongMeasuremanWindows

/-! B-Tier candidate · stage 1 · nodes 04–05 · uncompiled.
Index m denotes horizon m+1. Index k denotes paper budget k+2.
For each valid strict witness, cost is its first permissible budget index.
Native chart calibration and section measurability remain separate tasks.
-/

open Set
set_option autoImplicit false

namespace StrongMeasureman.AllDimensions

variable {D : Type} (W : Windows.{0,0} D)

abbrev Cost := ∀ m, W.Witness m → ℕ

def finiteTraces (c : Cost W) (m k : ℕ) : Set D :=
  {a | ∃ w : W.Witness m, W.trace m w = a ∧ c m w ≤ k}

theorem finiteTraces_mono (c : Cost W) (m : ℕ) :
    Monotone (finiteTraces W c m) := by
  rintro i j hij a ⟨w, hw, hi⟩
  exact ⟨w, hw, hi.trans hij⟩

theorem finiteTraces_exhaust (c : Cost W) (m : ℕ) :
    (⋃ k, finiteTraces W c m k) = W.admitted m := by
  ext a
  constructor
  · intro h
    obtain ⟨k, w, hw, _⟩ := mem_iUnion.mp h
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact mem_iUnion.mpr ⟨c m w, w, hw, le_refl _⟩

end StrongMeasureman.AllDimensions
