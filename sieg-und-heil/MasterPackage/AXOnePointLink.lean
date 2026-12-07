/-!
# DEPRECATED MODEL

This historical module over-identifies the single registered principal
AHVRPNT object with every primitive-character endpoint.

Do not use it as the canonical AX-to-one-point bridge.

Use MasterPackage.AXOnePointLinkV2, which requires a genuine character-wise
family and anchors only its modulus-one principal member to the registered AX
object.
-/

import MasterPackage.SectorIdentity
import LanglandsAssembly.AHVRPNTATierToSharp

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AXOnePointLink

open LanglandsAssembly
open SectorIdentity

/-!
# Registered AX -> one-point sharp reconstruction link

The registered A-Tierable layer contains one principal AHVRPNT object.
The existing sharp-cutoff adapter requires a character-wise endpoint whose
prime and zero statistics are literally the sharp arithmetic statistics.

This module states exactly the missing identification for the registered AX
object and proves that, once supplied, it closes the MASTER_PACKAGE one-point
sector. No sharp reconstruction or Challenger inhabitant is assumed directly.
-/

structure RegisteredPrincipalAHVRPNTSharpIdentification
    (AX : AXInputs) where
  prime_identification :
    ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q)
      (hχ : χ.IsPrimitive)
      (X : ℕ) (f : TestFunction),
      AX.AX_PRINCIPAL_AHVRPNT.primeStatistic X f =
        AHVRPNTSharpCutoff.primeStatistic χ X f
  zero_identification :
    ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q)
      (hχ : χ.IsPrimitive)
      (f : TestFunction),
      AX.AX_PRINCIPAL_AHVRPNT.zeroStatistic f =
        AHVRPNTSharpCutoff.zeroStatistic χ f

def RegisteredPrincipalAHVRPNTSharpIdentification.toCharacterwiseEndpoint
    {AX : AXInputs}
    (I : RegisteredPrincipalAHVRPNTSharpIdentification AX) :
    AHVRPNTATierToSharp.CharacterwiseSharpAHVRPNTEndpoint where
  endpoint := fun _q _inst _χ _hχ => AX.AX_PRINCIPAL_AHVRPNT
  prime_identification := by
    intro q _ χ hχ X f
    exact I.prime_identification q χ hχ X f
  zero_identification := by
    intro q _ χ hχ f
    exact I.zero_identification q χ hχ f

theorem MASTER_ONE_POINT_OF_REGISTERED_AX_IDENTIFICATION
    (U : UniversalCompletedLFamily)
    (AX : AXInputs)
    (I : RegisteredPrincipalAHVRPNTSharpIdentification AX) :
    AHVRSectorStatement U AX .onePoint := by
  change AHVRPNTATierToSharp.SharpLiftConditions
  exact ⟨I.toCharacterwiseEndpoint⟩

abbrev RegisteredOnePointIdentification : Prop :=
  Nonempty
    (RegisteredPrincipalAHVRPNTSharpIdentification REGISTERED_AX_INPUTS)

theorem REGISTERED_ONE_POINT_OF_IDENTIFICATION
    (U : UniversalCompletedLFamily)
    (h : RegisteredOnePointIdentification) :
    AHVRSectorStatement U REGISTERED_AX_INPUTS .onePoint := by
  rcases h with ⟨I⟩
  exact MASTER_ONE_POINT_OF_REGISTERED_AX_IDENTIFICATION
    U REGISTERED_AX_INPUTS I

#print axioms MasterPackage.AXOnePointLink.REGISTERED_ONE_POINT_OF_IDENTIFICATION

end MasterPackage.AXOnePointLink
