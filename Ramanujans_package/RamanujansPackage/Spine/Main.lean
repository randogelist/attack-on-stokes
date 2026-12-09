import RamanujansPackage.Spine.WA01_CompactDuality
import RamanujansPackage.Spine.WA03_SatakeRecovery

set_option autoImplicit false
noncomputable section

namespace RamanujansPackage

/-- The selected project theorem with the explicit AHVRPNT input. -/
theorem AHVRPNT_RS_SPECIALISATION_CONDITIONAL
    (F : RSFamily) (W : DirichletRSTestTransport F)
    (P : ∀ (π : F.Representation) (I : SafeInterval (F.datum π)),
      RSCompactDuality (F.datum π) I)
    (h : AHVRPNT) : RSLocalL1Bound F :=
  AHVRPNT_RS_SPECIALISATION_OF_TRANSPORT F W P h

/-- Conditional downstream capstone. None of the providers stores the final
target, and the historical axiom ahvrpntUnconditional is not invoked. -/
theorem RAMANUJAN_AX_WA_WX_CONDITIONAL_CLOSURE
    (F : RSFamily) (W : DirichletRSTestTransport F)
    (P : ∀ (π : F.Representation) (I : SafeInterval (F.datum π)),
      RSCompactDuality (F.datum π) I)
    (I : ∀ π : F.Representation, SafeInterval (F.datum π))
    (J : ∀ π : F.Representation, JumpAnalysis (F.datum π) (I π))
    (Q : RSQuadraticReadout F) (R : SatakeBlockRecovery F)
    (E : PrimePowerScaleEnvelope) (h : AHVRPNT) :
    RSLocalL1Bound F ∧ RAMANUJAN_1_4 F := by
  have hlocal := AHVRPNT_RS_SPECIALISATION_CONDITIONAL F W P h
  exact ⟨hlocal, RAMANUJAN_1_4_OF_RS_LOCAL_L1 F hlocal I J Q R E⟩

end RamanujansPackage
