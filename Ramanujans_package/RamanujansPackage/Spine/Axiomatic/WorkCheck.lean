import RamanujansPackage.Spine.Axiomatic.Main

set_option autoImplicit false
noncomputable section

namespace RamanujansPackage.Axiomatic

/-!
Native work-check candidate for the exact conditional spine.
The five explicitly authorized edge axioms are retained; all actual
family/provider inputs and AHVRPNT remain arguments. This module only
checks signatures and compositions. It does not assert a family or
provide a mathematical proof of any admitted edge.
-/

/-- Check the exact frozen primary endpoint, independently of WA02/WA03. -/
example (F : RSFamily) (W : DirichletRSTestTransport F)
    (P : ∀ (π : F.Representation) (I : SafeInterval (F.datum π)),
      RSCompactDuality (F.datum π) I) :
    AHVRPNT → RSLocalL1Bound F :=
  AHVRPNT_RS_SPECIALISATION_EDGE_CLOSURE F W P

/-- Check the root signature rather than just the existence of a constant. -/
example (F : RSFamily) (B : BridgeInputs F) :
    AHVRPNT → RSLocalL1Bound F ∧ RAMANUJAN_1_4 F :=
  RAMANUJAN_AX_WA_WX_AXIOMATIC_CLOSURE F B

/-- The selected primary bound and the downstream conclusion refer to the
same representation family; no alternate family may enter the receiver. -/
example (F : RSFamily) (B : BridgeInputs F) (h : AHVRPNT) :
    SpineNodes F :=
  AXIOMATIC_SPINE_NODES F B h

end RamanujansPackage.Axiomatic

-- These commands are intended only for the assigned native E-backed worker.
#print axioms RamanujansPackage.Axiomatic.AHVRPNT_RS_SPECIALISATION_EDGE_CLOSURE
#print axioms RamanujansPackage.Axiomatic.AXIOMATIC_SPINE_NODES
#print axioms RamanujansPackage.Axiomatic.RAMANUJAN_AX_WA_WX_AXIOMATIC_CLOSURE
