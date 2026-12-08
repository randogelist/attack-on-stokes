import UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.AX_EXPRESSION_CIRCUIT_DEPTH.NATIVE_SUB_PACKAGE_MAIN

set_option autoImplicit false
noncomputable section

namespace UniversalPrimeMonsterTheorem

-- Independent arbitrary-prime endpoint: no explicit PolynomialBound premise.
example (q : ℕ) [Fact q.Prime] : ExpressionBound q :=
  ax05_native q

-- Exercise the full inequality with the actual division-free expression model.
example (q : ℕ) [Fact q.Prime] (c : Circuit (ZMod q))
    (hc : 2 ≤ imageCard q c.polynomial) :
    q - 1 ≤ (imageCard q c.polynomial - 1) * 2 ^ c.mulDepth :=
  ax05_native q c hc

-- Binary compression specialization, without adding a research premise.
example (q : ℕ) [Fact q.Prime] (c : Circuit (ZMod q))
    (hc : imageCard q c.polynomial = 2) :
    q - 1 ≤ 2 ^ c.mulDepth := by
  have hs : 2 ≤ imageCard q c.polynomial := by omega
  have h := ax05_native q c hs
  simpa [hc] using h

-- These readouts belong only to an authorized native worker build.
#check UNIVERSAL_PRIME_EXPRESSION_DEPTH_native
#print axioms UNIVERSAL_PRIME_EXPRESSION_DEPTH_native
#check ax05_native
#print axioms ax05_native

end UniversalPrimeMonsterTheorem
