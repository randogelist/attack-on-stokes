import Spine.M07.Closure
import Spine.M02.CriticalAdmission
import Spine.M02.HeatBudgetAdmission
import Spine.M07.ConditionalPackage
import Spine.M07.RegularRepresentation
import Spine.M09.RegularRetraction

/-!
Direct conditional spine entrypoint.
M04 variational identities -> M06 decay/convergence -> M07 exact conditional endpoint.
Other frozen Main edges are NOT asserted complete by this import module.
-/

/-! The critical-admission subspine adds abstract typed contracts and scalar
soundness lemmas only. Native critical PDE realization is pending. -/

/-! The seven-edge conditional package is now imported. It remains an
abstract bridge candidate until all exact endpoint audits pass. -/

/-! R01--R13 add the conditional regular representation and retraction
frontier. The original seven edges remain supporting infrastructure.
The added modules are not yet Netcup-verified. R09 is a conjecture
definition, not an asserted theorem. -/
