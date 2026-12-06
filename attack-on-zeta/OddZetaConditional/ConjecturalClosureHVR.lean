import OddZetaConditional.ConjecturalClosureCore
import OddZetaConditional.SoftAxioms

/-!
# Conjectural attachment to the actual historical scalar HVR receiver

Every packet below is identified with the actual mixed circle energy used
by the existing odd-zeta theorem. It is not an unrelated scalar sequence.
The imported SoftAxioms layer retains its existing phase, circle, Jensen,
sharp-AHVRPNT and primitive-GRH assumptions.

This module declares no new axiom. Two new research obligations are named
as propositions: realization from canonical admission, and transport from
the project's five native endpoint inputs. The opt-in admitted module
will expose any assumed inhabitants under their own names.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.ConjecturalClosureHVR

open ConjecturalClosureCore

/-- Subexponential HVR packets whose zeroth cells read the actual odd-zeta
circle energies, simultaneously at all intended weights. -/
def UniformHistoricalHVRReadout : Prop :=
  ∀ (k : ℕ) (hk : 1 ≤ k),
    Nonempty (SoftAxioms.HistoricalScalarHVRReadout k hk)

/-- OPEN reverse realization: canonical admission must construct actual
matched scalar HVR readouts, with the existing circle data retained. -/
def CanonicalToHistoricalHVR : Prop :=
  CONJECTURE_ZETA_ODD → UniformHistoricalHVRReadout

/-- OPEN project transfer: the five native QQRH/HVR/principal-AHVR inputs
must produce the matched mixed-energy packets used by this receiver. -/
def NativeEndpointBatchToHistoricalHVR : Prop :=
  LanglandsAssembly.NativeEndpointBatch → UniformHistoricalHVRReadout

theorem ALL_ODD_ZETA_IRRATIONAL_OF_HISTORICAL_HVR
    (h : UniformHistoricalHVRReadout) : AllOddZetaIrrational := by
  intro k hk
  obtain ⟨H⟩ := h k hk
  exact SoftAxioms.ODD_ZETA_FROM_HISTORICAL_SCALAR_HVR k hk H

theorem CONJECTURE_ZETA_ODD_OF_HISTORICAL_HVR
    (hcomplete : IrrationalityToCanonicalAdmission)
    (h : UniformHistoricalHVRReadout) : CONJECTURE_ZETA_ODD :=
  (ALL_ODD_ZETA_IRRATIONAL_IFF_CONJECTURE_ZETA_ODD hcomplete).mp
    (ALL_ODD_ZETA_IRRATIONAL_OF_HISTORICAL_HVR h)

/-- Both directions are visible: HVR soundness is an existing receiver;
the reverse realization and canonical completeness are conjectural inputs. -/
theorem CONJECTURE_ZETA_ODD_IFF_HISTORICAL_HVR
    (hcomplete : IrrationalityToCanonicalAdmission)
    (hrealize : CanonicalToHistoricalHVR) :
    CONJECTURE_ZETA_ODD ↔ UniformHistoricalHVRReadout :=
  ⟨hrealize, CONJECTURE_ZETA_ODD_OF_HISTORICAL_HVR hcomplete⟩

theorem ALL_ODD_ZETA_IRRATIONAL_IFF_HISTORICAL_HVR
    (hcomplete : IrrationalityToCanonicalAdmission)
    (hrealize : CanonicalToHistoricalHVR) :
    AllOddZetaIrrational ↔ UniformHistoricalHVRReadout :=
  (ALL_ODD_ZETA_IRRATIONAL_IFF_CONJECTURE_ZETA_ODD hcomplete).trans
    (CONJECTURE_ZETA_ODD_IFF_HISTORICAL_HVR hcomplete hrealize)

/-- The project route uses the actual batch data through the named transfer.
It does not use a conjecture-zeta-odd axiom or assume the final goal. -/
theorem ALL_ODD_ZETA_IRRATIONAL_OF_NATIVE_ENDPOINT_BATCH
    (htransfer : NativeEndpointBatchToHistoricalHVR)
    (N : LanglandsAssembly.NativeEndpointBatch) : AllOddZetaIrrational :=
  ALL_ODD_ZETA_IRRATIONAL_OF_HISTORICAL_HVR (htransfer N)

theorem CONJECTURE_ZETA_ODD_OF_NATIVE_ENDPOINT_BATCH
    (hcomplete : IrrationalityToCanonicalAdmission)
    (htransfer : NativeEndpointBatchToHistoricalHVR)
    (N : LanglandsAssembly.NativeEndpointBatch) : CONJECTURE_ZETA_ODD :=
  CONJECTURE_ZETA_ODD_OF_HISTORICAL_HVR hcomplete (htransfer N)

end AttackOnZeta.ConjecturalClosureHVR
