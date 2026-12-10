import MontgomeryTheoremPackage.Spine.Receiver
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.UpperFlexibleReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeTwoFaceAssembly_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreKroneckerReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreAsymptoticsPort_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CorePairSumKroneckerBridge_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.SquareMassFromCriticalSupport_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Classical/theoremic support for the thin-core reduced route.

No Montgomery research conclusion is stored in this structure.
-/
structure ActualWA07CoreSupport (hRH : RiemannHypothesis) : Type where
  zeroCountPort : ClassicalZeroCountPort
  squareMassPort : CriticalZeroSupportToHighShellSquareMass
  coreLimits : CriticalZeroSupportToFaceCoreLimits
  reproduction : FlexibleFourthLocalReproductionPort
  terminal : FlexibleFourthSupToActualTailPort hRH
  kroneckerCore : QuantitativeKroneckerFaceCorePort
  li81 : Li81SplineTwoFaceReceiver hRH

/--
Current thinnest prepared research payload for the actual ordinary theorem.

The same core Kronecker law serves the positive face and removes exact upper
pair collisions; the only additional upper input is nonzero-frequency mixing.
-/
structure ActualWA07CoreResearchContent : Prop where
  face : CanonicalFaceCoreKroneckerLogarithmicLI
  upper : CriticalHighShellNonzeroPairMixingFlexibleLaw

/-- Thin-core shared donor plus nonzero mixing supplies actual WA01. -/
theorem actualWA07_core_upper_to_WA01
    (hRH : RiemannHypothesis)
    (S : ActualWA07CoreSupport hRH)
    (W : ActualWA07CoreResearchContent) :
    WA_MONTGOMERY_UNIFORM_BOUNDARY actualPrimeCountingProfile := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hSq : CriticalHighShellSquareMassLaw :=
    criticalZeroSupport_to_highShellSquareMass S.squareMassPort Z
  have hPair : CriticalHighShellCenteredPairSumFlexibleLaw :=
    coreFaceKronecker_and_nonzeroMixing_to_flexiblePairSum
      W.face W.upper
  have hWA04 :=
    pairSumFlexible_to_actual_WA04
      hRH Z hSq S.reproduction S.terminal hPair
  exact WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.to_WA01 hWA04

/-- Thin-core Kronecker donor supplies the exact retained WA05 witness. -/
theorem actualWA07_core_face_to_WA05
    (hRH : RiemannHypothesis)
    (S : ActualWA07CoreSupport hRH)
    (hFace : CanonicalFaceCoreKroneckerLogarithmicLI) :
    WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.Holds := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hAsym : FaceCoreAsymptotics :=
    criticalZeroSupport_to_faceCoreAsymptotics S.coreLimits Z
  exact coreKroneckerLI_to_positiveFaceRecurrence
    Z hAsym S.kroneckerCore hFace

/-- Thin-core face donor supplies both actual lower recurrence interfaces. -/
theorem actualWA07_core_face_to_WA02_WA03
    (hRH : RiemannHypothesis)
    (S : ActualWA07CoreSupport hRH)
    (hFace : CanonicalFaceCoreKroneckerLogarithmicLI) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds actualPrimeCountingProfile ∧
      WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds actualPrimeCountingProfile := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hWA05 :
      WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.Holds :=
    actualWA07_core_face_to_WA05 hRH S hFace
  exact
    ⟨WA05_to_actual_WA02_from_classicalSupport
        hRH Z S.li81.1 hWA05,
      WA05_to_actual_WA03_from_classicalSupport
        hRH Z S.li81.2 hWA05⟩

/--
Strongest prepared actual-zeta reduced capstone.

Research content is exactly:
  * thin-core logarithmic Kronecker small-divisor law;
  * nonzero pair-sum mixing with one positive logarithmic reserve.

All other fields are classical/theorem-port or deterministic receiver work.
-/
theorem ACTUAL_MONTGOMERY_FROM_CORE_REDUCED_WA07
    (hRH : RiemannHypothesis)
    (S : ActualWA07CoreSupport hRH)
    (W : ActualWA07CoreResearchContent) :
    MontgomeryMaximalPNT actualPrimeCountingProfile := by
  have hUpper := actualWA07_core_upper_to_WA01 hRH S W
  have hLower := actualWA07_core_face_to_WA02_WA03 hRH S W.face
  exact
    (MontgomeryTheoremPackage.montgomery_ax_wa_normal_form
      actualPrimeCountingProfile).2
      ⟨hUpper, hLower⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
