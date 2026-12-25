import Erdos687Jacobs.Spine.PAPClosure
import Erdos687Jacobs.Spine.FrozenErdosMinCentered

/-!
# FROZEN_ERDOS_MIN — named Lean interface for PAP-687

This module deliberately reuses the existing PAP687 carrier.  It adds
no new arithmetic hypothesis and does not duplicate the residue-budget
structure.  The sole unresolved field remains
PAP687.primeResidueBudget.
-/ 

namespace Erdos687Jacobs.Spine

/-- The named frozen minimum endpoint is definitionally the existing
PAP-687 carrier, including its exact every-cutoff and every-residue
assignment quantifiers. -/
abbrev FROZEN_ERDOS_MIN : Type := PAP687

/-- The new endpoint name introduces no change of mathematical content. -/
theorem frozenErdosMin_iff_PAP687 :
    FROZEN_ERDOS_MIN ↔ PAP687 := Iff.rfl

/-- Expose the exact unresolved strict occupancy budget under the
FROZEN_ERDOS_MIN name. -/
theorem frozenErdosMin_budget
    (h : FROZEN_ERDOS_MIN) :
    D90UnionBoundBudget h.initial :=
  h.primeResidueBudget

/-- The strict occupancy hypothesis can be read in its exact
centered-discrepancy form for every cutoff and residue assignment. -/
theorem frozenErdosMin_centered_form
    (h : FROZEN_ERDOS_MIN) :
    ∀ x (hx : 2 ≤ x) (a : ℕ → ℕ),
      frozenErdosMinCenteredDiscrepancy x h.initial a <
        (1 - frozenErdosMinHarmonicMass x h.initial) *
          frozenErdosMinPopulation x h.initial a :=
  (frozenErdosMin_uniformCenteredBudget_iff h.initial).1
    h.primeResidueBudget

/-- Build the named frozen endpoint from a proved uniform
centered-discrepancy estimate. -/
def frozenErdosMin_of_centeredBudget
    (I : D90UnionBoundInput)
    (h : ∀ x (hx : 2 ≤ x) (a : ℕ → ℕ),
      frozenErdosMinCenteredDiscrepancy x I a <
        (1 - frozenErdosMinHarmonicMass x I) *
          frozenErdosMinPopulation x I a) : FROZEN_ERDOS_MIN :=
  pap687_of_centeredBudget I h

/-- Reuse the already prepared conditional downstream receiver.
This theorem is conditional on the arithmetic endpoint itself. -/
theorem frozenErdosMin_conditional_closure
    (h : FROZEN_ERDOS_MIN) :
    Erdos687Jacobs.LeftToSolve.ERDOS687_MAIER_POMERANCE :=
  conditional_maier_pomerance_of_PAP687 h

end Erdos687Jacobs.Spine
