import MMSMPhysical.TotalAction.Realize.Spine.Core
import MMSMPhysical.TotalAction.Realize.Spine.Asymptotic

/-!
MMSM total action, BX30–35. The deterministic inputs are explicit.
The probability statements use the fixed registered law at each viscosity.
-/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize
open Native CXCore

/-- (59), using the frequency route. No probability assumption. -/
theorem main (s : ∀ i : MMSM.Case, 5 ≤ i.1.val → ∀ ν, RawBands i ν) :
    ∀ i : MMSM.Case, 5 ≤ i.1.val → ∀ ν, Realization i ν :=
  fun i hd ν => from_strips i ν hd (s i hd ν)

/-- (59), independently using (72). The tests are required on all data. -/
theorem weighted_main
    (s : ∀ i : MMSM.Case, 5 ≤ i.1.val → ∀ ν a, Nonempty (WeightedTests i ν a)) :
    ∀ i : MMSM.Case, 5 ≤ i.1.val → ∀ ν, Realization i ν :=
  fun i hd ν => from_weighted i ν hd (s i hd ν)

/-- The selected native event after the conditional deterministic step. -/
theorem under_quantum_exclusion
    (s : ∀ i : MMSM.Case, 5 ≤ i.1.val → ∀ ν, RawBands i ν)
    (cx : CX01) :
    ∀ i : MMSM.Case, 5 ≤ i.1.val → ∀ ν : MMSM.RealViscosity,
      selectedLaw i {a | J i ν a = ⊤} = 0 ∧ selectedLaw i (finiteSet i ν) = 1 :=
  MMSMPhysical.TotalAction.main (main s) cx

end MMSMPhysical.TotalAction.Realize
end
