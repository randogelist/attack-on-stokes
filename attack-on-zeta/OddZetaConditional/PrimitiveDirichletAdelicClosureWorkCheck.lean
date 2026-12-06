import OddZetaConditional.PrimitiveDirichletAdelicClosure

/-! Native work-check surface for the integrated conjectural closure. -/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.PrimitiveDirichletAdelicClosureWorkCheck

open PrimitiveDirichletLaguerreBounds
open PrimitiveDirichletAdelicClosure

example (M : Model) :
    ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS M →
      CONJECTURE_ZETA_ODD :=
  ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_CONJECTURE_ZETA_ODD M

example (M : Model) :
    ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS M →
      ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL M

#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.uniformGlobalContentSurplus_of_adelic_bridges
#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.conjectureZetaOdd_of_characterwiseBounds_and_adelic_bridges
#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_IFF_CHAIN
#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_CONJECTURE_ZETA_ODD
#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL
#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.primitivePLSI_to_allOddZetaIrrational
#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.sharpAHVRPNT_to_allOddZetaIrrational

end AttackOnZeta.PrimitiveDirichletAdelicClosureWorkCheck
