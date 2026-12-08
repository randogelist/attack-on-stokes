import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_UNIVERSAL_COMPRESSION_BOUND.NATIVE_SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

open Polynomial

namespace UniversalPrimeMonsterTheorem

example (q : ℕ) [Fact q.Prime] : PolynomialBound q :=
  UNIVERSAL_PRIME_POLYNOMIAL_COMPRESSION_native q

example (q : ℕ) [Fact q.Prime] (F : (ZMod q)[X])
    (hF : 2 ≤ imageCard q F) :
    q - 1 ≤ (imageCard q F - 1) * F.natDegree :=
  AX04_UNIVERSAL_COMPRESSION_BOUND q F hF

example (q : ℕ) [Fact q.Prime] (F : (ZMod q)[X])
    (hF : imageCard q F = 2) : q - 1 ≤ F.natDegree := by
  have h := AX04_UNIVERSAL_COMPRESSION_BOUND q F (by omega)
  simpa [hF] using h

#check UNIVERSAL_PRIME_POLYNOMIAL_COMPRESSION_native
#print axioms UNIVERSAL_PRIME_POLYNOMIAL_COMPRESSION_native
#check ax04_native
#print axioms ax04_native
#check AX04_UNIVERSAL_COMPRESSION_BOUND
#print axioms AX04_UNIVERSAL_COMPRESSION_BOUND

end UniversalPrimeMonsterTheorem
