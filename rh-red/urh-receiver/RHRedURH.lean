import RHRedURH.Receiver
import RHRed.RadialCheck

/-! Stable applications of the ordinary radial proof. Only the principal
test has no residual field or selected-family hypotheses. -/

namespace RHRedURH

theorem radialPrincipal : Principal := principal RHRed.RadialCheck.radialRH
theorem radialSix : Six := six RHRed.RadialCheck.radialRH
theorem radialCofinal : Cofinal := cofinal RHRed.RadialCheck.radialRH

#print axioms principal_iff
#print axioms grand
#print axioms mixed_iff
#print axioms radialPrincipal
#print axioms radialSix
#print axioms radialCofinal

end RHRedURH
