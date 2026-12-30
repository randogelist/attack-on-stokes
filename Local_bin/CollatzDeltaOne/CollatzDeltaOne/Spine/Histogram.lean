import CollatzUniformPrefixBound.Spine.Parity
import CollatzUniformPrefixBound.Spine.Primitive
import CollatzPrefixCount.Spine.Dyadic
import CollatzDeltaOne.Spine.RawMix
import CollatzDeltaOne.Spine.Abel

/-! Specialize the earlier general-power argument to the cubic exponent. -/
namespace CollatzDeltaOne
open ConditionalClosure.Reciprocal20 CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem histogram : Periods.DyadicHistogram 3 :=
  histogram_of_joint (m := 3) (joint_of_primitive 3 (primitive_decay (3+3)))

theorem shell_mix : Inverse.ShellMix := by
  obtain ⟨D,hD,hm⟩ := integer_to_mix (Periods.integer_of_histogram histogram)
  exact Inverse.shell_of_raw (Inverse.raw_of_mix hD hm)

end CollatzDeltaOne
