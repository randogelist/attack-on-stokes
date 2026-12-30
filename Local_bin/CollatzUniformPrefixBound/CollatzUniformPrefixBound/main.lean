import CollatzUniformPrefixBound
import CollatzUniformPrefixBound.Spine.Parity
import CollatzUniformPrefixBound.Spine.Primitive
import CollatzPrefixCount

/-! PreLean candidate for Leaner 3. The root module contains the original
declaration. Every proof below has a closed type, with no supplied mixing
estimate. No result from a Lean worker is bundled with this source. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace CollatzUniformPrefixBound
open ConditionalClosure ConditionalClosure.Reciprocal20

/-- BXM (28) for each fixed natural power. -/
theorem bxm (m : ℕ) : Joint m :=
  joint_of_primitive m (primitive_decay (m+3))

/-- The arithmetic input to the original prefix theorem. -/
theorem dyadic_histogram : Periods.DyadicHistogram 5002 :=
  histogram_of_joint (bxm 5002)

/-- Frozen target, with no additional parameter. -/
theorem main : ConditionalClosure.Reciprocal20.COLLATZ_UNIFORM_PREFIX_BOUND :=
  CollatzPrefixCount.prefix_bound dyadic_histogram

theorem uniform_count :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y X : ℕ, 1 ≤ Y →
      (prefixCount (OrbitTail Y) X : ℝ) ≤
        C * (Y : ℝ)^(-(5001 / 100000 : ℝ)) * (X : ℝ) :=
  main

theorem consequences :
    ConditionalClosure.COLLATZ_RECIPROCAL_SUMMABILITY_20 ∧ Nonempty TaoTailInput := by
  obtain ⟨C,hC,h⟩ := main
  exact of_bx34_count hC h

end CollatzUniformPrefixBound
