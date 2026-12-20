import PreLean.Spine.Admission.AHVRDifferential.main

/-!
# OZDI conditional on the differential cancellation conjecture

Import this module only to work under E04. For the hypothesis-parametric
result, import AHVRPNT_DIFFERENTIAL_OZDI and use OZDI.of_ahvrpnt_differential.
Neither the equivalence nor its receiver imports this assumption.
-/

set_option autoImplicit false

namespace OZDI.AssumingAHVRDifferential

/-- E04. Cancellation on polynomial relations remains conjectural. -/
axiom E04 : Secondgen.Admission.CX_AHVRPNT_DIFFERENTIAL

/-- N01 applied to the sole arithmetic assumption E04. -/
theorem statement : OZDI.Statement :=
  OZDI.of_ahvrpnt_differential E04

/-- The same conditional conclusion on the original admission coordinates. -/
theorem zetaJet_independent :
    AlgebraicIndependent ℚ Secondgen.Admission.zetaJet :=
  statement

end OZDI.AssumingAHVRDifferential

-- Compare the dependencies before and after the application of E04.
#print axioms Secondgen.Admission.algebraicIndependent_iff_ahvr_differential
#print axioms OZDI.statement_iff_ahvrpnt_differential
#print axioms OZDI.of_ahvrpnt_differential
#print axioms OZDI.AssumingAHVRDifferential.statement
#print axioms OZDI.AssumingAHVRDifferential.zetaJet_independent
