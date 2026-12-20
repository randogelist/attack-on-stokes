import AHVRPNT_DIFFERENTIAL_GOAL
import OZDI.Spine.Receiver

/-!
E01–E06 are supplied by the frozen goal module.
The receiver is BKQRH_OZI/OZDI/Spine/Receiver.lean.
Use this goal module without the parallel Criteria and main declarations.
-/

set_option autoImplicit false

namespace OZDI

open Secondgen.Admission

-- Check the two numerical families at the level of functions.
example : OZDI.jet = Secondgen.Admission.zetaJet := rfl

-- N01. Transport both directions of E06 to the project endpoint.
theorem statement_iff_ahvrpnt_differential :
    OZDI.Statement ↔ CX_AHVRPNT_DIFFERENTIAL := by
  have hJet : OZDI.Statement ↔ AlgebraicIndependent ℚ zetaJet := Iff.rfl
  exact hJet.trans algebraicIndependent_iff_ahvr_differential

-- The only arithmetic hypothesis is E04.
theorem of_ahvrpnt_differential
    (h : CX_AHVRPNT_DIFFERENTIAL) : OZDI.Statement :=
  statement_iff_ahvrpnt_differential.mpr h

end OZDI
