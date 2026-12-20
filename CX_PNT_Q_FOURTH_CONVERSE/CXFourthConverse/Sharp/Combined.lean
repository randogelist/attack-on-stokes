import CXFourthConverse.Sharp.main
import CXFourthConverse.Sharp.CheckPrefix
import CXFourthConverse.Sharp.CheckFive

/-!
Optional combined endpoint. This module imports the two resource-sensitive
kernel computations. Only the two analytical hypotheses remain in its types.
-/

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

theorem rh_iff_prime_product (hf : TruncatedPrimitive) (hm : XiMass) :
    _root_.RiemannHypothesis ↔ ∀ m : ℕ, 6 ≤ m →
      (m^2+4)^(m^10) < m^(2*m^10) * primeProduct (m^4)^8 :=
  rh_iff_six_of_formula hf hm checked_prefix

theorem sharp_start (hf : TruncatedPrimitive) (hm : XiMass) (s : ℕ) :
    From s ↔ _root_.RiemannHypothesis ∧ 6 ≤ s :=
  classify_starts (envelope_of_formula hf hm) checked_prefix five_bound s

#check rh_iff_prime_product
#check sharp_start
#print axioms rh_iff_prime_product
#print axioms sharp_start

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp
