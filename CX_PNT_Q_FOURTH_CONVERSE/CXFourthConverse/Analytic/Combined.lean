import CXFourthConverse.Analytic.main
import CXFourthConverse.Sharp.CheckPrefix
import CXFourthConverse.Sharp.CheckFive

/-! Combined target with an explicit argument for the remaining contour identity. -/

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

theorem rh_iff_prime_product_of_shift (hs : CofinalTentShift) :
    _root_.RiemannHypothesis ↔ ∀ m : ℕ, 6 ≤ m →
      (m^2+4)^(m^10) < m^(2*m^10) * primeProduct (m^4)^8 :=
  rh_iff_six_of_shift hs checked_prefix

theorem sharp_start_of_shift (hs : CofinalTentShift) (s : ℕ) :
    From s ↔ _root_.RiemannHypothesis ∧ 6 ≤ s :=
  classify_starts (envelope_of_tent (cofinal_iff_tent.mp hs)) checked_prefix five_bound s

theorem rh_iff_prime_product_of_tent (ht : TentFormula) :
    _root_.RiemannHypothesis ↔ From 6 :=
  rh_iff_six_of_tent ht checked_prefix

theorem rh_iff_prime_product_of_primitive (hf : TruncatedPrimitive) :
    _root_.RiemannHypothesis ↔ From 6 :=
  rh_iff_six_of_primitive hf checked_prefix

#check rh_iff_prime_product_of_shift
#check sharp_start_of_shift
#print axioms rh_iff_prime_product_of_shift
#print axioms sharp_start_of_shift
#print axioms rh_iff_prime_product_of_tent
#print axioms rh_iff_prime_product_of_primitive

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp
