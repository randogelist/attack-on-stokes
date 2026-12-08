import UNIVERSAL_PRIME_MONSTER_THEOREM.Target_Theorem

set_option autoImplicit false

namespace UniversalPrimeMonsterTheorem

example (q : ℕ) [Fact q.Prime] (h01 : PowerSumCancellation q)
    (h03 : FibreIndicatorWitness q) (h07image : PowerImageWitness q)
    (h07power : BalancedPowerWitness q) : MonsterPackage q :=
  UNIVERSAL_PRIME_MONSTER_THEOREM_of_subaxioms q h01 h03 h07image h07power

#check UNIVERSAL_PRIME_MONSTER_THEOREM_of_subaxioms
#print axioms UNIVERSAL_PRIME_MONSTER_THEOREM_of_subaxioms
#check UNIVERSAL_PRIME_BINARY_SHARP
#print axioms UNIVERSAL_PRIME_BINARY_SHARP

end UniversalPrimeMonsterTheorem
