import Frontdoor.ProjectClosure
import Frontdoor.ConcreteScaleLimit
import Frontdoor.PrefixEdge

/-!
FRONTDOOR assembled source entry point.

Primary prepared native endpoint:
  theorem NumberTheory.Frontdoor.frontdoor_native (b : ℕ) (hb : 2 ≤ b) :
    NumberTheory.Frontdoor.Statement b

Its candidate proof assembles concrete variable-series arithmetic, compact
and perfect topology, and positive finite critical Hausdorff measure. Its
explicit arguments are the base and the admission condition `2 ≤ b`.

The legacy endpoint `NumberTheory.Frontdoor.frontdoor_of_project_axioms`
is retained as an alias through a proof that invokes `frontdoor_native`.
The historical project research axiom declarations remain in their
interface module, but neither is invoked by the candidate endpoint proof.

Consult `FRONTDOOR_ADMISSION.json` for the recorded native verification
status, including the endpoint build and theorem-level axiom inspection.
This documentation does not assert a completed full-endpoint native pass,
provider final certification, or database admission.
-/
