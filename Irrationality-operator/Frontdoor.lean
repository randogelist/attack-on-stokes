import Frontdoor.ProjectClosure
import Frontdoor.ConcreteScaleLimit
import Frontdoor.PrefixEdge

/-!
FRONTDOOR assembled source entry point.

Prepared endpoint:
  NumberTheory.Frontdoor.frontdoor_of_project_axioms

This endpoint has proof bodies for the concrete arithmetic, topology, and
scale-balance connections. It uses the two authorized generic project
inputs. Its explicit arguments are the base and the condition `2 ≤ b`.

Intended axiom-free endpoint, not declared until the research inputs have
been replaced by checked proofs:
  theorem NumberTheory.Frontdoor.frontdoor (b : ℕ) (hb : 2 ≤ b) :
    NumberTheory.Frontdoor.Statement b

No native work pass, final certification, or database admission is asserted.
-/
