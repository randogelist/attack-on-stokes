import MontgomeryTheoremPackage.Spine.Receiver
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthDoubleLog_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreChenDiagonalCofinal_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CofinalSlackPrimeReceivers_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreAsymptoticsPort_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.SquareMassFromCriticalSupport_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeTwoFaceAssembly_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Theorem-port support for the diagonal sharp route.

Research statements are excluded from this structure.
-/
structure ActualWA07DiagonalSharpSupport (hRH : RiemannHypothesis) : Type where
  zeroCountPort : ClassicalZeroCountPort
  squareMassPort : CriticalZeroSupportToHighShellSquareMass
  coreLimits : CriticalZeroSupportToFaceCoreLimits
  doubleLogWick : DoubleLogWickAbsorption
  doubleLogReproduction : DoubleLogFourthLocalReproductionPort
  doubleLogTerminal : DoubleLogFourthSupToActualTailPort hRH
  chen : QuantitativeChenFaceCoreCompatiblePort
  chenBudgetChoice : ChenFixedBudgetChoice
  chenLocalization : ChenLocalizationFitsFaceBlock
  lowerScaleCofinal : FaceLowerCriticalScaleCalibrationCofinal
  negativeScaleCofinal : FaceNegativeTripleCriticalScaleCalibrationCofinal
  li81 : Li81SplineTwoFaceReceiver hRH

/--
Current thinnest prepared research payload.

Upper:
  double-log/Dini-scale centered pair-sum law.

Face:
  joint cofinality in critical-time slack and finite Chen coefficient budget.
-/
structure ActualWA07DiagonalSharpResearchContent : Prop where
  upper : CriticalHighShellCenteredPairSumDoubleLogLaw
  face : CanonicalFaceCoreDiagonalCofinalSmallDivisor

/-- Double-log upper research law supplies actual WA01. -/
theorem actualWA07_diagonalSharp_upper_to_WA01
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiagonalSharpSupport hRH)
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

/--
Joint cofinal Chen law supplies the weaker cofinal-slack phase recurrence.
-/
theorem actualWA07_diagonalSharp_face_to_cofinalRecurrence
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiagonalSharpSupport hRH)
    (hFace : CanonicalFaceCoreDiagonalCofinalSmallDivisor) :
    CofinalSlackPositiveFaceRecurrence := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hAsym : FaceCoreAsymptotics :=
    criticalZeroSupport_to_faceCoreAsymptotics S.coreLimits Z
  exact chenDiagonalCofinal_to_positiveFaceCofinalRecurrence
    Z hAsym S.chen S.chenBudgetChoice S.chenLocalization hFace

/-- Diagonal face law supplies both actual lower recurrence interfaces. -/
theorem actualWA07_diagonalSharp_face_to_WA02_WA03
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiagonalSharpSupport hRH)
    (hFace : CanonicalFaceCoreDiagonalCofinalSmallDivisor) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds actualPrimeCountingProfile ∧
      WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds actualPrimeCountingProfile := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hRec :=
    actualWA07_diagonalSharp_face_to_cofinalRecurrence hRH S hFace
  have hMass := criticalZeroSupport_to_splineFaceMassSharpLower Z
  exact
    ⟨cofinalSlackRecurrence_to_actual_WA02
        hRH hMass S.li81.1 S.lowerScaleCofinal
        faceBlockPrimeCofinality faceBlockTimeLower hRec,
      cofinalSlackRecurrence_to_actual_WA03
        hRH hMass S.li81.2 S.negativeScaleCofinal
        faceTripleBlockPrimeCofinality faceBlockTimeLower hRec⟩

/--
Diagonal sharp reduced actual-zeta Montgomery capstone.

Research content is exactly:
  * double-log/Dini-scale signed centered pair-sum law;
  * joint cofinal slack-and-budget compatible thin-core small-divisor law.
-/
theorem ACTUAL_MONTGOMERY_FROM_DIAGONAL_SHARP_WA07
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiagonalSharpSupport hRH)
    (W : ActualWA07DiagonalSharpResearchContent) :
    MontgomeryMaximalPNT actualPrimeCountingProfile := by
  have hUpper := actualWA07_diagonalSharp_upper_to_WA01 hRH S W.upper
  have hLower := actualWA07_diagonalSharp_face_to_WA02_WA03 hRH S W.face
  exact
    (MontgomeryTheoremPackage.montgomery_ax_wa_normal_form
      actualPrimeCountingProfile).2
      ⟨hUpper, hLower⟩

/--
The stronger sharp research payload maps theoremically to the diagonal one.
-/
theorem sharpResearchContent_to_diagonal
    (W : ActualWA07SharpResearchContent) :
    ActualWA07DiagonalSharpResearchContent :=
  { upper := W.upper
    face := cofinalBoundedCompatible_implies_diagonal W.face }

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
