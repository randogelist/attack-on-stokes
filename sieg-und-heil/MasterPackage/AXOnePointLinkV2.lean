import MasterPackage.SectorIdentity
import LanglandsAssembly.AHVRPNTATierToSharp

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AXOnePointLinkV2

open LanglandsAssembly
open SectorIdentity

/-!
# Honest registered AX -> one-point character-wise lift

The A-Tierable registry exposes one principal AHVRPNT object. It does not
expose a Dirichlet-character-indexed family.

Accordingly, the one-point master sector is linked to the registered AX layer
by a character-wise lift whose modulus-one principal member is anchored to the
registered principal object. The family itself remains an explicit closure
obligation.

This supersedes MasterPackage.AXOnePointLink, which over-identified the
single principal object with every primitive-character endpoint.
-/

structure RegisteredPrincipalAHVRPNTCharacterwiseLift
    (AX : AXInputs) where
  family :
    AHVRPNTATierToSharp.CharacterwiseSharpAHVRPNTEndpoint
  principal_anchor :
    family.endpoint
        1
        (1 : DirichletCharacter ℂ 1)
        (DirichletCharacter.isPrimitive_one_level_one (R := ℂ)) =
      AX.AX_PRINCIPAL_AHVRPNT

abbrev RegisteredOnePointLift : Prop :=
  Nonempty
    (RegisteredPrincipalAHVRPNTCharacterwiseLift REGISTERED_AX_INPUTS)

theorem REGISTERED_ONE_POINT_OF_CHARACTERWISE_LIFT
    (U : UniversalCompletedLFamily)
    (h : RegisteredOnePointLift) :
    AHVRSectorStatement U REGISTERED_AX_INPUTS .onePoint := by
  rcases h with ⟨L⟩
  change AHVRPNTATierToSharp.SharpLiftConditions
  exact ⟨L.family⟩

theorem REGISTERED_ONE_POINT_PRINCIPAL_ANCHOR
    (L :
      RegisteredPrincipalAHVRPNTCharacterwiseLift REGISTERED_AX_INPUTS) :
    L.family.endpoint
        1
        (1 : DirichletCharacter ℂ 1)
        (DirichletCharacter.isPrimitive_one_level_one (R := ℂ)) =
      REGISTERED_AX_INPUTS.AX_PRINCIPAL_AHVRPNT :=
  L.principal_anchor

#print axioms MasterPackage.AXOnePointLinkV2.REGISTERED_ONE_POINT_OF_CHARACTERWISE_LIFT

end MasterPackage.AXOnePointLinkV2
