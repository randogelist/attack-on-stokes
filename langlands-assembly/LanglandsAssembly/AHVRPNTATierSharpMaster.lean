import LanglandsAssembly.AHVRPNTATierToSharp
import LanglandsAssembly.AHVRPNTSharpCutoffMaster

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTATierSharpMaster

open AHVRPNTATierToSharp
open AHVRPNTSharpCutoff
open PoissonLelongTopLevel PLSIAxiomatic

/--
The sharp master closure with no direct use of the standalone
`ahvrpntUnconditional` axiom.

Its arithmetic input is instead a genuine character-wise realization of the
registered principal AHVRPNT contract, with exact identification of the
abstract prime/zero statistics with the literal sharp-cutoff statistics.
All remaining sharp analytic and cross-family conditions stay explicit in C.
-/
theorem A_TIER_AHVRPNT_TO_SHARP_MASTER
    (E : CharacterwiseSharpAHVRPNTEndpoint)
    (C : SharpCutoffMasterConditions) :
    MasterConclusions C :=
  AHVRPNT_SHARP_CUTOFF_MASTER_CLOSURE C
    (AHVRPNT_SHARP_OF_CHARACTERWISE_A_TIER_ENDPOINT E)

/-- Direct Grand-RH-plus projection of the A-Tier-to-sharp route. -/
theorem A_TIER_AHVRPNT_TO_GRAND_RH_PLUS
    (E : CharacterwiseSharpAHVRPNTEndpoint)
    (C : SharpCutoffMasterConditions) :
    GRAND_RH_PLUS selectedConditions.forward.langlandsFamily :=
  (A_TIER_AHVRPNT_TO_SHARP_MASTER E C).grandRH

/-- Direct primitive Dirichlet-GRH projection. -/
theorem A_TIER_AHVRPNT_TO_PRIMITIVE_DIRICHLET_GRH
    (E : CharacterwiseSharpAHVRPNTEndpoint)
    (C : SharpCutoffMasterConditions) :
    PoissonLelong.PrimitiveDirichletGRH :=
  (A_TIER_AHVRPNT_TO_SHARP_MASTER E C).primitiveGRH

/-- Direct selected Dedekind-RH projection. -/
theorem A_TIER_AHVRPNT_TO_DEDEKIND_RH
    (E : CharacterwiseSharpAHVRPNTEndpoint)
    (C : SharpCutoffMasterConditions) :
    DEDEKIND_RH selectedConditions.forward.dedekindFamily :=
  (A_TIER_AHVRPNT_TO_SHARP_MASTER E C).dedekindRH

/--
The exact proof obligation replacing the standalone sharp reconstruction axiom.
This theorem is only a proposition-level reduction; it does not assert an
inhabitant of the character-wise endpoint.
-/
def ReplacementCondition : Prop :=
  Nonempty CharacterwiseSharpAHVRPNTEndpoint

theorem REPLACEMENT_CONDITION_TO_SHARP
    (h : ReplacementCondition) :
    AHVRPNT_UNCONDITIONAL := by
  rcases h with ⟨E⟩
  exact AHVRPNT_SHARP_OF_CHARACTERWISE_A_TIER_ENDPOINT E

#print axioms A_TIER_AHVRPNT_TO_SHARP_MASTER
#print axioms A_TIER_AHVRPNT_TO_GRAND_RH_PLUS
#print axioms A_TIER_AHVRPNT_TO_PRIMITIVE_DIRICHLET_GRH
#print axioms A_TIER_AHVRPNT_TO_DEDEKIND_RH
#print axioms REPLACEMENT_CONDITION_TO_SHARP

end AHVRPNTATierSharpMaster
end LanglandsAssembly
