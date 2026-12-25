import Mo152672.Spine.S00_NativeAnchors
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# S05 — bounded-coefficient localization in Lp

This module isolates the scalar multiplication estimate needed after
localization. The coefficient is required to be in L-infinity and the
derivative term in the target finite Lp space.
-/

namespace OMA.S_mo_152672.Spine

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {p : ℝ≥0∞} {a f : X → ℝ}

/-- Multiplication by an L-infinity coefficient preserves finite Lp membership. -/
theorem localizedTerm_memLp
    (hf : MemLp f p μ) (ha : MemLp a ∞ μ) :
    MemLp (fun x => a x * f x) p μ := by
  exact hf.mul' ha (hpqr := ⟨by simp⟩)

end OMA.S_mo_152672.Spine
