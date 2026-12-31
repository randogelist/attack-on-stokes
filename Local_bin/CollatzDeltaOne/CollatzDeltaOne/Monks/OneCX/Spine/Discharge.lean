import CollatzDeltaOne.Monks.main
import CollatzDeltaOne.Positive.Trimmed.main

/-! Discharge the positive density input to the r1 Monks reduction.
The two declarations use the same ordinary basin and the same X+1 cutoff. -/
namespace CollatzDeltaOne.Monks.OneCX

set_option autoImplicit false

theorem positive_density : CollatzDeltaOne.Monks.CX_pos :=
  CollatzDeltaOne.Positive.Trimmed.main

/-- This density conclusion is available before any arithmetic hypothesis. -/
theorem dense_indices : CollatzDeltaOne.Monks.DenseIndices :=
  CollatzDeltaOne.Monks.dense_of_pos positive_density

end CollatzDeltaOne.Monks.OneCX
