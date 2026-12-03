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
  ConditionalCore.traceWithin (W.trace m) (c m) k

theorem finiteTraces_mono (c : Cost W) (m : ℕ) :
    Monotone (finiteTraces W c m) :=
  fun _ _ hij _ h => ConditionalCore.traceWithin_mono hij h

theorem finiteTraces_exhaust (c : Cost W) (m : ℕ) :
    (⋃ k, finiteTraces W c m k) = W.admitted m := by
  ext a
  exact mem_iUnion.trans (ConditionalCore.exists_traceWithin_iff (W.trace m) (c m) a)

end StrongMeasureman.AllDimensions
