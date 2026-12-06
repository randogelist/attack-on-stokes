import OddZetaConditional.PrimitiveDirichletAdelicClosure

/-! Native work-check surface for the reduced and packet-form closures. -/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.PrimitiveDirichletAdelicClosureWorkCheck

open PrimitiveDirichletLaguerreBounds
open PrimitiveDirichletAdelicClosure

example (M : Model) :
    ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS M →
      CONJECTURE_ZETA_ODD :=
  ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_CONJECTURE_ZETA_ODD M

example (M : Model) :
    ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS M →
      ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL M

example (M : Model) :
    ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS M →
      ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS M :=
  ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_HEIGHT_GRH_PLUS M

example (M : Model) :
    ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS M →
      ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL M

#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.denominatorHeightSurplus_of_finitePlaceContentSurplus
#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.uniformHeightSandwich_of_height_bridges
#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.conjectureZetaOdd_of_characterwiseBounds_and_height_bridges
#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_IFF_CHAIN
#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_CONJECTURE_ZETA_ODD
#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL
#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.PRIMITIVE_DIRICHLET_GRH_TO_ODD_ZETA_HEIGHT_SANDWICH_IFF
#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.allOddZetaIrrational_of_primitiveGRH_and_heightFrontier
#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_HEIGHT_GRH_PLUS
#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL
#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.primitivePLSI_to_allOddZetaIrrational
#print axioms AttackOnZeta.PrimitiveDirichletAdelicClosure.sharpAHVRPNT_to_allOddZetaIrrational

end AttackOnZeta.PrimitiveDirichletAdelicClosureWorkCheck
