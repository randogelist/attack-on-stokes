import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_FIBRE_INDICATOR.StandaloneSource

set_option autoImplicit false
noncomputable section

open Polynomial

namespace UniversalPrimeMonsterTheorem

example (q : ℕ) [Fact q.Prime] : FibreIndicatorWitness q :=
  fibreIndicatorWitness_native_candidate q

example (q : ℕ) [Fact q.Prime] (F : (ZMod q)[X])
    (hF : 2 ≤ imageCard q F) :
    ∃ G : (ZMod q)[X],
      G.natDegree ≤ (imageCard q F - 1) * F.natDegree ∧
      evalSum q G ≠ 0 :=
  fibreIndicatorWitness_native_candidate q F hF

#check @fibreIndicatorWitness_native_candidate
#print axioms fibreIndicatorWitness_native_candidate

end UniversalPrimeMonsterTheorem
