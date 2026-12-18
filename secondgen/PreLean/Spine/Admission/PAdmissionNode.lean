import PreLean.Spine.Admission.PFunctional
import PreLean.Spine.Arithmetic.GPFiniteGram

/-!
# P-ADMISSION: finite convergence node

This module packages the finite arithmetic relation, its differential
P-functional, and the GP Gram observable at one node. It does not assert
that the relation ideal is zero, that the spectral realization exists, or
that the admitted tangent family is separating.
-/

noncomputable section

open scoped BigOperators

namespace Secondgen.Admission

/-- Finite P-admission node: one polynomial relation, its exact arithmetic
evaluation condition, its finite coordinate support, and a declared tangent. -/
structure PAdmissionNode where
  coordinates : Finset Index
  polynomial : Poly
  relation : Relation polynomial
  support : SupportedOn coordinates polynomial
  tangent : Index → ℂ

/-- The admitted differential observable at the node. -/
def admittedPFunctional (A : PAdmissionNode) : ℂ :=
  PFunctional A.coordinates A.polynomial A.tangent

/-- The polynomial relation carried by a P-admission node evaluates to zero. -/
theorem admitted_relation_vanishes (A : PAdmissionNode) :
    evalP A.polynomial = 0 :=
  (relation_iff_eval_eq_zero A.polynomial).mp A.relation

/-- The P-functional of an admitted node is the finite sum over its declared
coordinate support. -/
theorem admittedPFunctional_eq (A : PAdmissionNode) :
    admittedPFunctional A =
      ∑ i ∈ A.coordinates, gradient A.polynomial i * A.tangent i := by
  rfl

/-- The admitted P-functional is zero exactly when its finite directional
response vanishes. This is definitional and makes no separation claim. -/
theorem admittedPFunctional_eq_zero_iff (A : PAdmissionNode) :
    admittedPFunctional A = 0 ↔
      ∑ i ∈ A.coordinates, gradient A.polynomial i * A.tangent i = 0 := by
  rfl

end Secondgen.Admission
