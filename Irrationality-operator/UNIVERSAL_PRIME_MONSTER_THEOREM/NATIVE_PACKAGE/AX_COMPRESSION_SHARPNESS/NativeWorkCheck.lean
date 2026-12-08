import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_COMPRESSION_SHARPNESS.NATIVE_SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

namespace UniversalPrimeMonsterTheorem

-- Exercise AX07's upstream-facing interface independently of its provider.
example (q : ℕ) [Fact q.Prime] (h04 : PolynomialBound q) :
    AX07SharpnessPackage q :=
  ax07_of_polynomial_bound q h04

example (q : ℕ) [Fact q.Prime] : AX07SharpnessPackage q :=
  ax07_native q

example (q : ℕ) [Fact q.Prime] : PowerImageWitness q :=
  (ax07_native q).power_image

example (q : ℕ) [Fact q.Prime] : BalancedPowerWitness q :=
  (ax07_native q).balanced_power

example (q : ℕ) [Fact q.Prime] : DivisorDegreeSharp q :=
  (ax07_native q).divisor_degree_sharp

example (q : ℕ) [Fact q.Prime] : DivisorDepthSharp q :=
  (ax07_native q).divisor_depth_sharp

example (q : ℕ) [Fact q.Prime] : AX07BinarySharp q :=
  ax07_binary_native q

#check ax07_of_polynomial_bound
#print axioms ax07_of_polynomial_bound
#check ax07_native
#print axioms ax07_native
#check ax07_binary_native
#print axioms ax07_binary_native

end UniversalPrimeMonsterTheorem
