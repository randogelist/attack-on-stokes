import OddZetaConditional.PrimitiveDirichletLaguerreBoundsCore
import LanglandsAssembly.AHVRPNTSharpCutoffClosure
import LanglandsAssembly.ATierableDirichletGRHIdentities

/-!
# Optional project entry points for primitive-Dirichlet Laguerre bounds

The literal GRH and PLSI receiving theorems live in
`PrimitiveDirichletLaguerreBoundsCore`.  This extension adds only the selected
abstract identity-atlas adapter and the standing sharp-AHVRPNT route.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.PrimitiveDirichletLaguerreBounds

open LanglandsAssembly
open LanglandsAssembly.AHVRPNTSharpCutoff

/-- Exact identification required before the selected abstract primitive node
can be reused as literal primitive Dirichlet GRH. -/
def SelectedPrimitiveGRHIdentification : Prop :=
  LanglandsAssembly.ATierableDirichletGRHIdentities.identities.closure.primitiveGRH ↔
    PoissonLelong.PrimitiveDirichletGRH

theorem characterwiseFiniteBounds_of_selectedPrimitiveNode
    (M : Model) (I : SelectedPrimitiveGRHIdentification)
    (h : LanglandsAssembly.ATierableDirichletGRHIdentities.identities.closure.primitiveGRH) :
    CharacterwiseFinitePrimeLaguerreBounds M :=
  characterwiseFiniteBounds_of_primitiveDirichletGRH M (I.mp h)

/-- The standing sharp-AHVRPNT receiver supplies the literal primitive-GRH
node when its full characterwise analytic provider package is available. -/
theorem characterwiseFiniteBounds_of_sharpAHVRPNT
    (M : Model)
    (P : ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q),
      chi.IsPrimitive → CharacterSharpCutoffProviders chi)
    (hSharp : AHVRPNT_UNCONDITIONAL) :
    CharacterwiseFinitePrimeLaguerreBounds M :=
  characterwiseFiniteBounds_of_primitiveDirichletGRH M
    (AHVRPNT_SHARP_CUTOFF_TO_GRH P hSharp)

end AttackOnZeta.PrimitiveDirichletLaguerreBounds
