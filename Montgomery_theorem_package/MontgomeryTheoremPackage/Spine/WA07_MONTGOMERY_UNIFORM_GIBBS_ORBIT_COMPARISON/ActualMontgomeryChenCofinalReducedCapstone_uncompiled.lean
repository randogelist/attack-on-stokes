import MontgomeryTheoremPackage.Spine.Receiver
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.UpperFlexibleReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeTwoFaceAssembly_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreChenCofinalLI_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreAsymptoticsPort_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.SquareMassFromCriticalSupport_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Theorem-port support for the cofinal fixed-budget Chen route. -/
structure ActualWA07ChenCofinalSupport (hRH : RiemannHypothesis) : Type where
  zeroCountPort : ClassicalZeroCountPort
  squareMassPort : CriticalZeroSupportToHighShellSquareMass
  coreLimits : CriticalZeroSupportToFaceCoreLimits
  reproduction : FlexibleFourthLocalReproductionPort
  terminal : FlexibleFourthSupToActualTailPort hRH
  chen : QuantitativeChenFaceCoreCompatiblePort
  chenBudgetChoice : ChenFixedBudgetChoice
  chenErrorAntitone : ChenFixedBudgetErrorAntitone
  chenLocalization : ChenLocalizationFitsFaceBlock
  li81 : Li81SplineTwoFaceReceiver hRH

/--
Current weakest prepared Chen-face research payload.

The face small-divisor law is required only on a cofinal set of finite
coefficient budgets. Exact bounded relations are allowed when quarter-phase
compatible.
-/
structure ActualWA07ChenCofinalResearchContent : Prop where
  face : CanonicalFaceCoreCofinalBoundedCompatibleSmallDivisor
  upper : CriticalHighShellCenteredPairSumFlexibleLaw

/-- Cofinal Chen face donor supplies the retained WA05 witness. -/
theorem actualWA07_chenCofinal_face_to_WA05
    (hRH : RiemannHypothesis)
    (S : ActualWA07ChenCofinalSupport hRH)
    (hFace : CanonicalFaceCoreCofinalBoundedCompatibleSmallDivisor) :
    WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.Holds := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hAsym : FaceCoreAsymptotics :=
    criticalZeroSupport_to_faceCoreAsymptotics S.coreLimits Z
  exact chenCofinalBoundedCompatible_to_WA05
    Z hAsym S.chen S.chenBudgetChoice S.chenErrorAntitone
      S.chenLocalization hFace

/-- Cofinal Chen face donor supplies both recurrence endpoints. -/
theorem actualWA07_chenCofinal_face_to_WA02_WA03
    (hRH : RiemannHypothesis)
    (S : ActualWA07ChenCofinalSupport hRH)
    (hFace : CanonicalFaceCoreCofinalBoundedCompatibleSmallDivisor) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds actualPrimeCountingProfile ∧
      WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds actualPrimeCountingProfile := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hWA05 := actualWA07_chenCofinal_face_to_WA05 hRH S hFace
  exact
    ⟨WA05_to_actual_WA02_from_classicalSupport hRH Z S.li81.1 hWA05,
      WA05_to_actual_WA03_from_classicalSupport hRH Z S.li81.2 hWA05⟩

/-- Upper connected-pair research content supplies actual WA01. -/
theorem actualWA07_chenCofinal_upper_to_WA01
    (hRH : RiemannHypothesis)
    (S : ActualWA07ChenCofinalSupport hRH)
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

/--
Cofinal-budget Chen reduced actual-zeta capstone.

Research content is exactly:
  * cofinally many fixed-budget target-compatible core small-divisor laws;
  * signed centered pair-sum positive-log-reserve law.
-/
theorem ACTUAL_MONTGOMERY_FROM_CHEN_COFINAL_REDUCED_WA07
    (hRH : RiemannHypothesis)
    (S : ActualWA07ChenCofinalSupport hRH)
    (W : ActualWA07ChenCofinalResearchContent) :
    MontgomeryMaximalPNT actualPrimeCountingProfile := by
  have hUpper := actualWA07_chenCofinal_upper_to_WA01 hRH S W.upper
  have hLower := actualWA07_chenCofinal_face_to_WA02_WA03 hRH S W.face
  exact
    (MontgomeryTheoremPackage.montgomery_ax_wa_normal_form
      actualPrimeCountingProfile).2
      ⟨hUpper, hLower⟩

/-- The stronger every-fixed-budget Chen research payload maps to the cofinal one. -/
theorem chenResearchContent_to_cofinal
    (W : ActualWA07ChenResearchContent) :
    ActualWA07ChenCofinalResearchContent :=
  { face := boundedCompatible_implies_cofinalBoundedCompatible W.face
    upper := W.upper }

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
