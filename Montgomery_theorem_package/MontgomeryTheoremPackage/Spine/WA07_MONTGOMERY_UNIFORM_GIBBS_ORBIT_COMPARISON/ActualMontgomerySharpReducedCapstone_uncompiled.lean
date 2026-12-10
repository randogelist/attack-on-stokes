import MontgomeryTheoremPackage.Spine.Receiver
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthDoubleLog_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreChenCofinalLI_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ChenErrorAntitone_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreAsymptoticsPort_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.SquareMassFromCriticalSupport_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeTwoFaceAssembly_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Theorem-port support for the sharpest current reduced route.

No open Montgomery research statement is stored here.
-/
structure ActualWA07SharpSupport (hRH : RiemannHypothesis) : Type where
  zeroCountPort : ClassicalZeroCountPort
  squareMassPort : CriticalZeroSupportToHighShellSquareMass
  coreLimits : CriticalZeroSupportToFaceCoreLimits
  doubleLogWick : DoubleLogWickAbsorption
  doubleLogReproduction : DoubleLogFourthLocalReproductionPort
  doubleLogTerminal : DoubleLogFourthSupToActualTailPort hRH
  chen : QuantitativeChenFaceCoreCompatiblePort
  chenBudgetChoice : ChenFixedBudgetChoice
  chenLocalization : ChenLocalizationFitsFaceBlock
  li81 : Li81SplineTwoFaceReceiver hRH

/--
Sharpest current prepared research payload for ordinary Montgomery.

Upper:
  only the borderline double-log signed centered pair-sum reserve.

Face:
  only cofinally many fixed-budget target-compatible core small-divisor laws.
-/
structure ActualWA07SharpResearchContent : Prop where
  upper : CriticalHighShellCenteredPairSumDoubleLogLaw
  face : CanonicalFaceCoreCofinalBoundedCompatibleSmallDivisor

/-- Double-log upper research law supplies actual WA01. -/
theorem actualWA07_sharp_upper_to_WA01
    (hRH : RiemannHypothesis)
    (S : ActualWA07SharpSupport hRH)
    (hUpper : CriticalHighShellCenteredPairSumDoubleLogLaw) :
    WA_MONTGOMERY_UNIFORM_BOUNDARY actualPrimeCountingProfile := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hSq : CriticalHighShellSquareMassLaw :=
    criticalZeroSupport_to_highShellSquareMass S.squareMassPort Z
  have hWA04 :=
    pairSumDoubleLog_to_actual_WA04
      hRH Z hSq S.doubleLogWick
      S.doubleLogReproduction S.doubleLogTerminal hUpper
  exact WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.to_WA01 hWA04

/-- Cofinal Chen face research law supplies exact WA05. -/
theorem actualWA07_sharp_face_to_WA05
    (hRH : RiemannHypothesis)
    (S : ActualWA07SharpSupport hRH)
    (hFace : CanonicalFaceCoreCofinalBoundedCompatibleSmallDivisor) :
    WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.Holds := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hAsym : FaceCoreAsymptotics :=
    criticalZeroSupport_to_faceCoreAsymptotics S.coreLimits Z
  exact chenCofinalBoundedCompatible_to_WA05
    Z hAsym S.chen S.chenBudgetChoice chenFixedBudgetErrorAntitone
      S.chenLocalization hFace

/-- Cofinal Chen face research law supplies both recurrence endpoints. -/
theorem actualWA07_sharp_face_to_WA02_WA03
    (hRH : RiemannHypothesis)
    (S : ActualWA07SharpSupport hRH)
    (hFace : CanonicalFaceCoreCofinalBoundedCompatibleSmallDivisor) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds actualPrimeCountingProfile ∧
      WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds actualPrimeCountingProfile := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hWA05 := actualWA07_sharp_face_to_WA05 hRH S hFace
  exact
    ⟨WA05_to_actual_WA02_from_classicalSupport hRH Z S.li81.1 hWA05,
      WA05_to_actual_WA03_from_classicalSupport hRH Z S.li81.2 hWA05⟩

/--
Sharpest current reduced actual-zeta Montgomery capstone.

Research content is exactly:
  * double-log centered pair-sum upper law;
  * cofinal fixed-budget compatible thin-core face small-divisor law.
-/
theorem ACTUAL_MONTGOMERY_FROM_SHARP_REDUCED_WA07
    (hRH : RiemannHypothesis)
    (S : ActualWA07SharpSupport hRH)
    (W : ActualWA07SharpResearchContent) :
    MontgomeryMaximalPNT actualPrimeCountingProfile := by
  have hUpper := actualWA07_sharp_upper_to_WA01 hRH S W.upper
  have hLower := actualWA07_sharp_face_to_WA02_WA03 hRH S W.face
  exact
    (MontgomeryTheoremPackage.montgomery_ax_wa_normal_form
      actualPrimeCountingProfile).2
      ⟨hUpper, hLower⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
