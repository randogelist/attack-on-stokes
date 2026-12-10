import MontgomeryTheoremPackage.Spine.Receiver
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.UpperFlexibleReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeTwoFaceAssembly_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreChenReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreAsymptoticsPort_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.SquareMassFromCriticalSupport_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Theorem-port support for the fixed-budget Chen reduced route. -/
structure ActualWA07ChenSupport (hRH : RiemannHypothesis) : Type where
  zeroCountPort : ClassicalZeroCountPort
  squareMassPort : CriticalZeroSupportToHighShellSquareMass
  coreLimits : CriticalZeroSupportToFaceCoreLimits
  reproduction : FlexibleFourthLocalReproductionPort
  terminal : FlexibleFourthSupToActualTailPort hRH
  chen : QuantitativeChenFaceCoreCompatiblePort
  chenBudgetChoice : ChenFixedBudgetChoice
  chenLocalization : ChenLocalizationFitsFaceBlock
  li81 : Li81SplineTwoFaceReceiver hRH

/--
Current weakest prepared research payload for the actual ordinary theorem.

The face law requires every FIXED dual coefficient budget M separately, not a
budget growing with the number of zeros.  Exact bounded relations are allowed
when they are quarter-phase compatible.
-/
structure ActualWA07ChenResearchContent : Prop where
  face : CanonicalFaceCoreBoundedCompatibleSmallDivisor
  upper : CriticalHighShellCenteredPairSumFlexibleLaw

/-- Upper connected-pair research content supplies actual WA01. -/
theorem actualWA07_chen_upper_to_WA01
    (hRH : RiemannHypothesis)
    (S : ActualWA07ChenSupport hRH)
    (hUpper : CriticalHighShellCenteredPairSumFlexibleLaw) :
    WA_MONTGOMERY_UNIFORM_BOUNDARY actualPrimeCountingProfile := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hSq : CriticalHighShellSquareMassLaw :=
    criticalZeroSupport_to_highShellSquareMass S.squareMassPort Z
  have hWA04 :=
    pairSumFlexible_to_actual_WA04
      hRH Z hSq S.reproduction S.terminal hUpper
  exact WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.to_WA01 hWA04

/-- Fixed-budget Chen face donor supplies exact WA05. -/
theorem actualWA07_chen_face_to_WA05
    (hRH : RiemannHypothesis)
    (S : ActualWA07ChenSupport hRH)
    (hFace : CanonicalFaceCoreBoundedCompatibleSmallDivisor) :
    WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.Holds := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hAsym : FaceCoreAsymptotics :=
    criticalZeroSupport_to_faceCoreAsymptotics S.coreLimits Z
  exact chenBoundedCompatible_to_WA05
    Z hAsym S.chen S.chenBudgetChoice S.chenLocalization hFace

/-- Fixed-budget Chen face donor supplies both actual recurrence endpoints. -/
theorem actualWA07_chen_face_to_WA02_WA03
    (hRH : RiemannHypothesis)
    (S : ActualWA07ChenSupport hRH)
    (hFace : CanonicalFaceCoreBoundedCompatibleSmallDivisor) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds actualPrimeCountingProfile ∧
      WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds actualPrimeCountingProfile := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hWA05 := actualWA07_chen_face_to_WA05 hRH S hFace
  exact
    ⟨WA05_to_actual_WA02_from_classicalSupport hRH Z S.li81.1 hWA05,
      WA05_to_actual_WA03_from_classicalSupport hRH Z S.li81.2 hWA05⟩

/--
Strongest prepared fixed-budget actual-zeta Montgomery capstone.

Research content is exactly:
  * thin-core bounded-coefficient target-compatible small-divisor law;
  * signed centered pair-sum fourth log-reserve law.
-/
theorem ACTUAL_MONTGOMERY_FROM_CHEN_REDUCED_WA07
    (hRH : RiemannHypothesis)
    (S : ActualWA07ChenSupport hRH)
    (W : ActualWA07ChenResearchContent) :
    MontgomeryMaximalPNT actualPrimeCountingProfile := by
  have hUpper := actualWA07_chen_upper_to_WA01 hRH S W.upper
  have hLower := actualWA07_chen_face_to_WA02_WA03 hRH S W.face
  exact
    (MontgomeryTheoremPackage.montgomery_ax_wa_normal_form
      actualPrimeCountingProfile).2
      ⟨hUpper, hLower⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
