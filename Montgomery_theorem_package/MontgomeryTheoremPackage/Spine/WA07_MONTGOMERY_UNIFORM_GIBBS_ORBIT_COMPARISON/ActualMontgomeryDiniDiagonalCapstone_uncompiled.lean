import MontgomeryTheoremPackage.Spine.Receiver
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthDini_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.UpperTerminalIndex_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreChenDiagonalCofinal_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ChenBudgetChoice_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ChenLocalizationProof_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CofinalSlackPrimeReceivers_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CofinalScaleCalibrationProofs_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreAsymptoticsPort_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.SquareMassFromCriticalSupport_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeTwoFaceAssembly_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Theorem-port support for the exact Dini/diagonal reduced route.
-/
structure ActualWA07DiniDiagonalSupport (hRH : RiemannHypothesis) : Type where
  zeroCountPort : ClassicalZeroCountPort
  squareMassPort : CriticalZeroSupportToHighShellSquareMass
  diniUpper : DiniPairSumToActualWA04Port hRH
  coreLimits : CriticalZeroSupportToFaceCoreLimits
  chen : QuantitativeChenFaceCoreCompatiblePort
  li81 : Li81SplineTwoFaceReceiver hRH

/--
Thinnest current prepared research payload.

Upper:
  exact dyadic Dini-small centered pair-sum fourth-root budget.

Face:
  joint cofinality in critical-time slack and finite compatible Chen budget.
-/
structure ActualWA07DiniDiagonalResearchContent : Prop where
  upper : CriticalHighShellCenteredPairSumDiniLaw
  face : CanonicalFaceCoreDiagonalCofinalSmallDivisor

/-- Exact Dini upper law supplies actual WA01. -/
theorem actualWA07_diniDiagonal_upper_to_WA01
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiniDiagonalSupport hRH)
    (hUpper : CriticalHighShellCenteredPairSumDiniLaw) :
    WA_MONTGOMERY_UNIFORM_BOUNDARY actualPrimeCountingProfile := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hSq : CriticalHighShellSquareMassLaw :=
    criticalZeroSupport_to_highShellSquareMass S.squareMassPort Z
  have hWA04 :=
    S.diniUpper Z hSq upperFourthTerminalIndexExists hUpper
  exact WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.to_WA01 hWA04

/-- Joint cofinal Chen law supplies the cofinal-slack phase recurrence. -/
theorem actualWA07_diniDiagonal_face_to_cofinalRecurrence
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiniDiagonalSupport hRH)
    (hFace : CanonicalFaceCoreDiagonalCofinalSmallDivisor) :
    CofinalSlackPositiveFaceRecurrence := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hAsym : FaceCoreAsymptotics :=
    criticalZeroSupport_to_faceCoreAsymptotics S.coreLimits Z
  exact chenDiagonalCofinal_to_positiveFaceCofinalRecurrence
    Z hAsym S.chen chenFixedBudgetChoice
      (faceCoreAsymptotics_to_chenLocalizationFits hAsym) hFace

/-- Joint cofinal Chen law supplies both actual lower recurrence interfaces. -/
theorem actualWA07_diniDiagonal_face_to_WA02_WA03
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiniDiagonalSupport hRH)
    (hFace : CanonicalFaceCoreDiagonalCofinalSmallDivisor) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds actualPrimeCountingProfile ∧
      WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds actualPrimeCountingProfile := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hRec :=
    actualWA07_diniDiagonal_face_to_cofinalRecurrence hRH S hFace
  have hMass := criticalZeroSupport_to_splineFaceMassSharpLower Z
  exact
    ⟨cofinalSlackRecurrence_to_actual_WA02
        hRH hMass S.li81.1 faceLowerCriticalScaleCalibrationCofinal
        faceBlockPrimeCofinality faceBlockTimeLower hRec,
      cofinalSlackRecurrence_to_actual_WA03
        hRH hMass S.li81.2 faceNegativeTripleCriticalScaleCalibrationCofinal
        faceTripleBlockPrimeCofinality faceBlockTimeLower hRec⟩

/--
Exact Dini/diagonal reduced actual-zeta Montgomery capstone.

Research content is exactly:
  * Dini-small dyadic signed centered pair-sum fourth-root budget;
  * joint cofinal slack-and-budget compatible thin-core small-divisor law.
-/
theorem ACTUAL_MONTGOMERY_FROM_DINI_DIAGONAL_WA07
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiniDiagonalSupport hRH)
    (W : ActualWA07DiniDiagonalResearchContent) :
    MontgomeryMaximalPNT actualPrimeCountingProfile := by
  have hUpper := actualWA07_diniDiagonal_upper_to_WA01 hRH S W.upper
  have hLower := actualWA07_diniDiagonal_face_to_WA02_WA03 hRH S W.face
  exact
    (MontgomeryTheoremPackage.montgomery_ax_wa_normal_form
      actualPrimeCountingProfile).2
      ⟨hUpper, hLower⟩

/--
The stronger double-log/diagonal research payload maps to the exact Dini one.
-/
def DoubleLogDiagonalToDiniResearch : Prop :=
  DoubleLogImpliesDini →
    ActualWA07DiagonalSharpResearchContent →
      ActualWA07DiniDiagonalResearchContent

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
