import CubicPrimeWitnesses.Spine.Product

/-!
Cubic prime witnesses. The three claims have no analytic hypotheses.
E01 constructs distinct cube roots, E02 controls the polynomial LCM,
and E03 bounds a product of distinct primes above an arbitrary cutoff.
-/

set_option autoImplicit false

namespace CubicPrimeWitnesses

theorem E01_E03 : E01 ∧ E02 ∧ E03 :=
  ⟨e01, e02, e03⟩

end CubicPrimeWitnesses

#print axioms CubicPrimeWitnesses.e01
#print axioms CubicPrimeWitnesses.e02
#print axioms CubicPrimeWitnesses.e03
#print axioms CubicPrimeWitnesses.E01_E03
