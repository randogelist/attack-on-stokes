import RHRedPrimeRoot.RRProfile.BX26.Spine.Growth
import RHRedPrimeRoot.FullDirichlet.main

/-! R05 BX26. The reverse implication uses the LCM inequality, weak PNT and
the level-one Riesz criterion. The separate contour package supplies the
analytic envelope for the forward implication. -/
set_option autoImplicit false

namespace RHRedPrimeRoot.RRProfile.BX26

/-- The eventual converse is derived internally. Only the upper bound remains. -/
theorem four_iff_rh (hu : _root_.RiemannHypothesis → CenteredUpper) :
    IntegerTest 4 ↔ _root_.RiemannHypothesis :=
  ⟨fun h => rh_of_eventual (four_to_eventual h), fun h => centered_to_four (hu h)⟩

theorem four_iff_full (hu : _root_.RiemannHypothesis → CenteredUpper) :
    IntegerTest 4 ↔ DirichletLZerosOnLine :=
  (four_iff_rh hu).trans RHRedPrimeRoot.FullDirichlet.RH_iff_full

theorem four_iff_full_of_envelope (h : _root_.RiemannHypothesis → Envelope) :
    IntegerTest 4 ↔ DirichletLZerosOnLine :=
  (iff_of_envelope h).trans RHRedPrimeRoot.FullDirichlet.RH_iff_full

theorem full_of_four (h : IntegerTest 4) : DirichletLZerosOnLine :=
  RHRedPrimeRoot.FullDirichlet.RH_to_full (rh_of_four h)

theorem full_of_odd_cubic (h : OddCubic) : DirichletLZerosOnLine :=
  RHRedPrimeRoot.FullDirichlet.RH_to_full (rh_of_odd_cubic h)

#print axioms lcm_divides_iff
#print axioms V_prod
#print axioms base_minimal
#print axioms centered_to_four
#print axioms logV_eq_primeSum
#print axioms finite_four
#print axioms four_of_envelope
#print axioms doubling
#print axioms eventual_lower
#print axioms square_lower
#print axioms rh_of_four
#print axioms le_J_iff
#print axioms J_four_iff
#print axioms odd_J_iff
#print axioms rh_of_odd_J
#print axioms rh_of_odd_cubic
#print axioms rh_of_eventual
#print axioms full_of_odd_cubic
#print axioms full_of_four
#print axioms four_iff_full_of_envelope

end RHRedPrimeRoot.RRProfile.BX26
