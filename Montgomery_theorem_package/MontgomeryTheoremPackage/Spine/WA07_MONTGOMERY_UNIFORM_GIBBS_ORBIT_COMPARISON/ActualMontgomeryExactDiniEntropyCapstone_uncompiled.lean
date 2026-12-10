import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualMontgomeryDiniDiagonalCapstone_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellExactDiniFunctional_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreDiagonalEntropyGap_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Sharpest currently prepared upstream research payload.

Upper:
  exact positive-part dyadic Dini functional of the signed centered pair energy.

Face:
  exact finite-budget entropy-gap condition consumed by Chen localization.

Neither field prescribes an arbitrary logarithmic power or an arbitrary
exponential small-divisor profile.
-/
structure ActualWA07ExactDiniEntropyResearchContent : Prop where
  upper : CriticalHighShellExactPairDiniLaw
  face : CanonicalFaceCoreDiagonalEntropyGap

/-- Exact positive-part Dini functional supplies actual WA01. -/
theorem actualWA07_exactDiniEntropy_upper_to_WA01
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiniDiagonalSupport hRH)
    (hUpper : CriticalHighShellExactPairDiniLaw) :
    WA_MONTGOMERY_UNIFORM_BOUNDARY actualPrimeCountingProfile := by
  have hEnvelope : CriticalHighShellCenteredPairSumDiniLaw :=
    exactPairDini_iff_envelopeDini.mp hUpper
  exact actualWA07_diniDiagonal_upper_to_WA01 hRH S hEnvelope

/-- Exact entropy-gap face law supplies the cofinal-slack phase recurrence. -/
theorem actualWA07_exactDiniEntropy_face_to_cofinalRecurrence
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiniDiagonalSupport hRH)
    (hFace : CanonicalFaceCoreDiagonalEntropyGap) :
    CofinalSlackPositiveFaceRecurrence := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hAsym : FaceCoreAsymptotics :=
    criticalZeroSupport_to_faceCoreAsymptotics S.coreLimits Z
  exact chenEntropyGap_to_positiveFaceCofinalRecurrence
    Z hAsym S.chen chenFixedBudgetChoice hFace

/-- Exact entropy-gap face law supplies both actual lower recurrence interfaces. -/
theorem actualWA07_exactDiniEntropy_face_to_WA02_WA03
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiniDiagonalSupport hRH)
    (hFace : CanonicalFaceCoreDiagonalEntropyGap) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds actualPrimeCountingProfile ∧
      WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds actualPrimeCountingProfile := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hRec :=
    actualWA07_exactDiniEntropy_face_to_cofinalRecurrence hRH S hFace
  have hMass := criticalZeroSupport_to_splineFaceMassSharpLower Z
  exact
    ⟨cofinalSlackRecurrence_to_actual_WA02
        hRH hMass S.li81.1 faceLowerCriticalScaleCalibrationCofinal
        faceBlockPrimeCofinality faceBlockTimeLower hRec,
      cofinalSlackRecurrence_to_actual_WA03
        hRH hMass S.li81.2 faceNegativeTripleCriticalScaleCalibrationCofinal
        faceTripleBlockPrimeCofinality faceBlockTimeLower hRec⟩

/--
Exact-threshold WA07 reduced capstone.

Research content is exactly:
  * positive part of signed centered pair energy has Dini-small fourth-root
    dyadic mass relative to (log H)^2;
  * for cofinally selectable slack/budget pairs, compatible bounded zero
    relations admit a gap whose Chen entropy/localization ratio tends to zero.
-/
theorem ACTUAL_MONTGOMERY_FROM_EXACT_DINI_ENTROPY_WA07
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiniDiagonalSupport hRH)
    (W : ActualWA07ExactDiniEntropyResearchContent) :
    MontgomeryMaximalPNT actualPrimeCountingProfile := by
  have hUpper :=
    actualWA07_exactDiniEntropy_upper_to_WA01 hRH S W.upper
  have hLower :=
    actualWA07_exactDiniEntropy_face_to_WA02_WA03 hRH S W.face
  exact
    (MontgomeryTheoremPackage.montgomery_ax_wa_normal_form
      actualPrimeCountingProfile).2
      ⟨hUpper, hLower⟩

/--
The stronger Dini/exponential-diagonal payload maps theoremically to the exact
threshold payload.
-/
theorem diniDiagonal_to_exactDiniEntropy
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiniDiagonalSupport hRH)
    (W : ActualWA07DiniDiagonalResearchContent) :
    ActualWA07ExactDiniEntropyResearchContent := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hAsym : FaceCoreAsymptotics :=
    criticalZeroSupport_to_faceCoreAsymptotics S.coreLimits Z
  refine
    { upper := ?_
      face := ?_ }
  · exact exactPairDini_iff_envelopeDini.mpr W.upper
  · exact diagonalSmallDivisor_to_entropyGap
      Z (faceCoreAsymptotics_to_chenLocalizationFits hAsym) W.face

/-- Compatibility proposition name for the proved payload reduction. -/
def DiniDiagonalToExactDiniEntropy
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiniDiagonalSupport hRH) : Prop :=
  ActualWA07DiniDiagonalResearchContent →
    ActualWA07ExactDiniEntropyResearchContent

theorem diniDiagonalToExactDiniEntropy
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiniDiagonalSupport hRH) :
    DiniDiagonalToExactDiniEntropy hRH S := by
  intro W
  exact diniDiagonal_to_exactDiniEntropy hRH S W

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
