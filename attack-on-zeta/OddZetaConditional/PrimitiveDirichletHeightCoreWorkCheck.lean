import OddZetaConditional.PrimitiveDirichletHeightCore

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.PrimitiveDirichletHeightCoreWorkCheck

open PrimitiveDirichletLaguerreBounds
open PrimitiveDirichletHeightCore

example (M : Model) :
    ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS M →
      CONJECTURE_ZETA_ODD :=
  ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_CONJECTURE_ZETA_ODD M

example (M : Model) :
    ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS M →
      ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL M

#print axioms AttackOnZeta.PrimitiveDirichletHeightCore.uniformHeightSandwich_of_height_bridges
#print axioms AttackOnZeta.PrimitiveDirichletHeightCore.conjectureZetaOdd_of_characterwiseBounds_and_height_bridges
#print axioms AttackOnZeta.PrimitiveDirichletHeightCore.ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_IFF_CHAIN
#print axioms AttackOnZeta.PrimitiveDirichletHeightCore.ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_CONJECTURE_ZETA_ODD
#print axioms AttackOnZeta.PrimitiveDirichletHeightCore.ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL
#print axioms AttackOnZeta.PrimitiveDirichletHeightCore.PRIMITIVE_DIRICHLET_GRH_TO_ODD_ZETA_HEIGHT_SANDWICH_IFF

end AttackOnZeta.PrimitiveDirichletHeightCoreWorkCheck
