import CXFourthConverse.Spine.Integer

/-!
The converse and the resulting equivalences. The RH parameter is used
only in the reverse analytic direction. The forward implication is
the existing principal fourth-power theorem.
-/

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse

open RHRed.FourthConverse

theorem all_cutoffs_of_rh (hrh : _root_.RiemannHypothesis) : RootLower logC :=
  psi_iff_prime_lower.mp (psi_lower_of_rh hrh)

theorem fourth_root_lower_of_rh (hrh : _root_.RiemannHypothesis) : FourthRootLower :=
  fourth_of_all (all_cutoffs_of_rh hrh)

theorem CX_PNT_Q_FOURTH_of_riemannHypothesis (hrh : _root_.RiemannHypothesis) :
    CX_PNT_Q_FOURTH :=
  cx_of_fourth (fourth_root_lower_of_rh hrh)

theorem cx_of_prime_squares (h : RHRed.PrimeSquareLower) : CX_PNT_Q_FOURTH :=
  cx_of_fourth (fourth_of_prime_squares h)

theorem rh_iff_cx : _root_.RiemannHypothesis ↔ CX_PNT_Q_FOURTH :=
  ⟨CX_PNT_Q_FOURTH_of_riemannHypothesis, riemannHypothesis_of_CX_PNT_Q_FOURTH⟩

theorem rh_iff_fourth_root_lower : _root_.RiemannHypothesis ↔ FourthRootLower :=
  ⟨fourth_root_lower_of_rh, fun h => rh_iff_cx.mpr (cx_of_fourth h)⟩

theorem rh_iff_all_cutoffs : _root_.RiemannHypothesis ↔ RootLower logC :=
  ⟨all_cutoffs_of_rh, fun h => rh_iff_fourth_root_lower.mpr (fourth_of_all h)⟩

theorem rh_iff_integer : _root_.RiemannHypothesis ↔ IntegerCriterion :=
  rh_iff_fourth_root_lower.trans fourth_iff_integer

/-- Literal statement with the two integer quantifiers and the original product. -/
theorem rh_iff_uniform_product :
    _root_.RiemannHypothesis ↔ ∃ b : ℕ, 1 ≤ b ∧ ∀ m : ℕ, 1 ≤ m →
      (2*m^2+1)^(m^10) ≤ (2*m^2)^(m^10) * b^(m^6) * primeProduct (m^4) :=
  rh_iff_integer

#check CX_PNT_Q_FOURTH_of_riemannHypothesis
#check cx_of_prime_squares
#check rh_iff_cx
#check rh_iff_all_cutoffs
#check rh_iff_uniform_product
#print axioms RHRed.FourthConverse.integrated_box_of_rh
#print axioms RHRed.FourthConverse.psi_lower_of_rh
#print axioms primeSum_eq_prefix
#print axioms logC_eq_prefix
#print axioms log_lcmProduct
#print axioms prime_power_gap
#print axioms psi_iff_prime_lower
#print axioms fourth_of_prime_squares
#print axioms cx_of_prime_squares
#print axioms fourth_iff_integer
#print axioms CX_PNT_Q_FOURTH_of_riemannHypothesis
#print axioms rh_iff_cx
#print axioms rh_iff_all_cutoffs
#print axioms rh_iff_uniform_product

end Secondgen.Admission.OddURH.PrincipalFourth.Converse
