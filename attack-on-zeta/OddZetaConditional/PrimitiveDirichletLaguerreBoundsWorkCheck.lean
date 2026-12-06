import OddZetaConditional.PrimitiveDirichletLaguerreBounds

/-! Native work-check surface for the first edge of the adelic chain. -/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.PrimitiveDirichletLaguerreBoundsWorkCheck

open LanglandsAssembly
open PrimitiveDirichletLaguerreBounds

example (M : Model) :
    PoissonLelong.PrimitiveDirichletGRH →
      CharacterwiseFinitePrimeLaguerreBounds M :=
  characterwiseFiniteBounds_of_primitiveDirichletGRH M

#print axioms AttackOnZeta.PrimitiveDirichletLaguerreBounds.grandRH_of_primitiveDirichletGRH
#print axioms AttackOnZeta.PrimitiveDirichletLaguerreBounds.finiteCoefficient_eq_finitePrimeLaguerre
#print axioms AttackOnZeta.PrimitiveDirichletLaguerreBounds.characterwiseFiniteBounds_of_primitiveDirichletGRH
#print axioms AttackOnZeta.PrimitiveDirichletLaguerreBounds.characterwiseFiniteBounds_of_primitivePLSI
#print axioms AttackOnZeta.PrimitiveDirichletLaguerreBounds.characterwiseFiniteBounds_of_sharpAHVRPNT

end AttackOnZeta.PrimitiveDirichletLaguerreBoundsWorkCheck
