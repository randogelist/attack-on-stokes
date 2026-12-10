import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualMontgomeryExactDiniEntropyCapstone_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreCofinalEntropyGap_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CofinalHeightPrimeReceivers_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Current sharpest prepared non-circular research payload.

Upper:
  exact positive-part signed pair Dini functional.

Face:
  joint cofinality in slack, finite Chen budget, and face height, with only the
  exact entropy/gap ratio required at the selected heights.
-/
structure ActualWA07ExactDiniCofinalEntropyResearchContent : Prop where
  upper : CriticalHighShellExactPairDiniLaw
  face : CanonicalFaceCoreCofinalEntropyGap

/-- Height-cofinal entropy-gap face law supplies the weak recurrence actually needed. -/
theorem actualWA07_cofinalEntropy_face_to_recurrence
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiniDiagonalSupport hRH)
    (hFace : CanonicalFaceCoreCofinalEntropyGap) :
    CofinalHeightPositiveFaceRecurrence := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hAsym : FaceCoreAsymptotics :=
    criticalZeroSupport_to_faceCoreAsymptotics S.coreLimits Z
  exact chenCofinalEntropyGap_to_positiveFaceRecurrence
    Z hAsym S.chen chenFixedBudgetChoice hFace

/-- Height-cofinal entropy-gap law supplies both actual lower recurrence interfaces. -/
theorem actualWA07_cofinalEntropy_face_to_WA02_WA03
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiniDiagonalSupport hRH)
    (hFace : CanonicalFaceCoreCofinalEntropyGap) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds actualPrimeCountingProfile ∧
      WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds actualPrimeCountingProfile := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hRec :=
    actualWA07_cofinalEntropy_face_to_recurrence hRH S hFace
  have hMass := criticalZeroSupport_to_splineFaceMassSharpLower Z
  exact
    ⟨cofinalHeightRecurrence_to_actual_WA02
        hRH hMass S.li81.1 faceLowerCriticalScaleCalibrationCofinal
        faceBlockPrimeCofinality faceBlockTimeLower hRec,
      cofinalHeightRecurrence_to_actual_WA03
        hRH hMass S.li81.2 faceNegativeTripleCriticalScaleCalibrationCofinal
        faceTripleBlockPrimeCofinality faceBlockTimeLower hRec⟩

/--
Exact-Dini / height-cofinal entropy-gap reduced Montgomery capstone.
-/
theorem ACTUAL_MONTGOMERY_FROM_EXACT_DINI_COFINAL_ENTROPY_WA07
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiniDiagonalSupport hRH)
    (W : ActualWA07ExactDiniCofinalEntropyResearchContent) :
    MontgomeryMaximalPNT actualPrimeCountingProfile := by
  have hUpper :=
    actualWA07_exactDiniEntropy_upper_to_WA01 hRH S W.upper
  have hLower :=
    actualWA07_cofinalEntropy_face_to_WA02_WA03 hRH S W.face
  exact
    (MontgomeryTheoremPackage.montgomery_ax_wa_normal_form
      actualPrimeCountingProfile).2
      ⟨hUpper, hLower⟩

/--
The eventual entropy-gap payload maps theoremically to the height-cofinal one.
-/
theorem exactDiniEntropy_to_cofinalEntropy
    (W : ActualWA07ExactDiniEntropyResearchContent) :
    ActualWA07ExactDiniCofinalEntropyResearchContent :=
  { upper := W.upper
    face := diagonalEntropyGap_to_cofinalEntropyGap W.face }

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
