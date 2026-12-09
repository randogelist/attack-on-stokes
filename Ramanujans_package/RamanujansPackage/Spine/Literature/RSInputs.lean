import RamanujansPackage.Spine.Contracts

set_option autoImplicit false
noncomputable section

namespace RamanujansPackage.Literature

/-!
Literature-backed Rankin--Selberg inputs.

Sources: Jacquet--Piatetski-Shapiro--Shalika, Rankin--Selberg convolutions
(1983); Soundararajan--Thorner, Weak subconvexity without a Ramanujan
hypothesis (2019), Section 2, especially Lemmas 2.2--2.3 and Appendix A
by Brumley, arXiv:1804.03654.

These statements describe actual, correctly normalized automorphic data.
RSFamily is an abstract data structure, not the type of actual automorphic
representations. We therefore require these three exact readouts as
explicit inputs, rather than asserting them for every arbitrary RSFamily.
-/

/-- Literature input packet for an exactly realized Rankin--Selberg family.
The fields are established classical properties of actual unitary cuspidal
self-convolutions, but this formal model's identification with those
convolutions is not constructed here. -/
structure RSClassicalInputs (F : RSFamily) : Prop where
  LIT_AX02_quadratic : RSQuadraticReadout F
  LIT_RS_absoluteConvergence :
    ∀ π : F.Representation, RSAbsoluteConvergence (F.datum π)
  LIT_RS_logDerivative :
    ∀ π : F.Representation, RSLogDerivativeIdentity (F.datum π)

end RamanujansPackage.Literature
