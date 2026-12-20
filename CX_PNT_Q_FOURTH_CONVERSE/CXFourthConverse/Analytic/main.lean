import CXFourthConverse.Sharp.main
import CXFourthConverse.Analytic.Spine.Shift

/-!
Sharp converse after extracting the zero-mass bound from the xi product.
The finite prefix is a separate argument in this inexpensive entry point.
-/

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

/-- The earlier formulation now takes only the integrated formula and the prefix. -/
theorem rh_iff_six_of_primitive (hf : TruncatedPrimitive) (hp : PrefixCertificate) :
    _root_.RiemannHypothesis ↔ From 6 :=
  rh_iff_from_six (fun hrh => envelope_of_formula hf (xi_mass_of_rh hrh) hrh) hp

/-- An alternative with only the local explicit formula as analytic input. -/
theorem rh_iff_six_of_tent (ht : TentFormula) (hp : PrefixCertificate) :
    _root_.RiemannHypothesis ↔ From 6 :=
  rh_iff_from_six (envelope_of_tent ht) hp

theorem rh_iff_tail_of_shift (hs : CofinalTentShift) :
    _root_.RiemannHypothesis ↔ From 32 :=
  rh_iff_from_32 (envelope_of_tent (cofinal_iff_tent.mp hs))

theorem rh_iff_six_of_shift (hs : CofinalTentShift) (hp : PrefixCertificate) :
    _root_.RiemannHypothesis ↔ ∀ m : ℕ, 6 ≤ m →
      (m^2+4)^(m^10) < m^(2*m^10) * primeProduct (m^4)^8 :=
  rh_iff_six_of_tent (cofinal_iff_tent.mp hs) hp

theorem cx_iff_six_of_shift (hs : CofinalTentShift) (hp : PrefixCertificate) :
    CX_PNT_Q_FOURTH ↔ From 6 :=
  cx_iff_from_six (envelope_of_tent (cofinal_iff_tent.mp hs)) hp

#print CofinalTentShift
#print TentFormula
#print defect
#check xi_mass_of_rh
#check rh_iff_six_of_primitive
#check rh_iff_six_of_shift
#print axioms xi_mass_of_rh
#print axioms box_tendsto
#print axioms chosenBox_tendsto
#print axioms chosenTent_tendsto
#print axioms tent_of_chosen_limits
#print axioms trivial_summable
#print axioms vertical_hasSum
#print axioms vertical_limit
#print axioms second_prime_sum
#print axioms tent_iff_affine
#print axioms tentError_tendsto
#print axioms cofinal_iff_full_limit
#print axioms cofinal_iff_tent
#print axioms truncated_of_tent
#print axioms rh_iff_six_of_primitive
#print axioms rh_iff_six_of_tent
#print axioms rh_iff_tail_of_shift
#print axioms rh_iff_six_of_shift
#print axioms cx_iff_six_of_shift

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp
