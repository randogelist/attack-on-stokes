import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualMontgomeryDiniDiagonalCapstone_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellCanonicalDiniRatio_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreWeightedScalar_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreWeightedBudgetReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CofinalHeightPrimeReceivers_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Theorem-port support for the weighted-scalar WA07 route.

The weighted Chen theorem reconstruction is support, not research content.
All ordinary upper/zero-count/Li81 support is inherited from the exact Dini
support package.
-/
structure ActualWA07WeightedScalarSupport
    (hRH : RiemannHypothesis) : Type where
  base : ActualWA07DiniDiagonalSupport hRH
  chenWeighted : QuantitativeChenFaceCoreWeightedBudgetPort

/--
Current weighted scalar research normal form.

Upper:
  canonical positive-part pair Dini ratio tends to zero.

Face:
  after choosing a sufficiently large slack, the total coordinatewise weighted
  Chen cost is arbitrarily small at cofinally large heights.
-/
structure ActualWA07WeightedScalarResearchContent : Prop where
  upper : CriticalHighShellCanonicalDiniRatioLaw
  face : CanonicalFaceCoreWeightedScalarCostLaw

/-- Canonical upper scalar law supplies the actual uniform boundary. -/
theorem actualWA07_weightedScalar_upper_to_WA01
    (hRH : RiemannHypothesis)
    (S : ActualWA07WeightedScalarSupport hRH)
    (hUpper : CriticalHighShellCanonicalDiniRatioLaw) :
    WA_MONTGOMERY_UNIFORM_BOUNDARY actualPrimeCountingProfile := by
  have hExact : CriticalHighShellExactPairDiniLaw :=
    canonicalRatio_to_exactPairDini hUpper
  have hDini : CriticalHighShellCenteredPairSumDiniLaw :=
    exactPairDini_iff_envelopeDini.mp hExact
  exact actualWA07_diniDiagonal_upper_to_WA01 hRH S.base hDini

/-- Weighted scalar face law supplies the cofinal-height recurrence. -/
theorem actualWA07_weightedScalar_face_to_recurrence
    (hRH : RiemannHypothesis)
    (S : ActualWA07WeightedScalarSupport hRH)
    (hFace : CanonicalFaceCoreWeightedScalarCostLaw) :
    CofinalHeightPositiveFaceRecurrence := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.base.zeroCountPort hRH
  have hAsym : FaceCoreAsymptotics :=
    criticalZeroSupport_to_faceCoreAsymptotics S.base.coreLimits Z
  have hWeighted :
      CanonicalFaceCoreWeightedBudgetSlackCofinalEntropyGap :=
    scalarCost_to_weightedSlackEntropyGap hFace
  exact weightedSlackCofinalEntropyGap_to_recurrence
    hAsym S.chenWeighted hWeighted

/-- Weighted scalar face law supplies both actual lower recurrence interfaces. -/
theorem actualWA07_weightedScalar_face_to_WA02_WA03
    (hRH : RiemannHypothesis)
    (S : ActualWA07WeightedScalarSupport hRH)
    (hFace : CanonicalFaceCoreWeightedScalarCostLaw) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds actualPrimeCountingProfile ∧
      WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds actualPrimeCountingProfile := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.base.zeroCountPort hRH
  have hRec :=
    actualWA07_weightedScalar_face_to_recurrence hRH S hFace
  have hMass := criticalZeroSupport_to_splineFaceMassSharpLower Z
  exact
    ⟨cofinalHeightRecurrence_to_actual_WA02
        hRH hMass S.base.li81.1 faceLowerCriticalScaleCalibrationCofinal
        faceBlockPrimeCofinality faceBlockTimeLower hRec,
      cofinalHeightRecurrence_to_actual_WA03
        hRH hMass S.base.li81.2 faceNegativeTripleCriticalScaleCalibrationCofinal
        faceTripleBlockPrimeCofinality faceBlockTimeLower hRec⟩

/--
Weighted-scalar conditional Montgomery capstone.

Research content is now just two scalar asymptotic statements:
  * upperCanonicalDiniRatio -> 0;
  * weighted face Chen total cost -> 0 cofinally after slack selection.
-/
theorem ACTUAL_MONTGOMERY_FROM_WEIGHTED_SCALAR_WA07
    (hRH : RiemannHypothesis)
    (S : ActualWA07WeightedScalarSupport hRH)
    (W : ActualWA07WeightedScalarResearchContent) :
    MontgomeryMaximalPNT actualPrimeCountingProfile := by
  have hUpper := actualWA07_weightedScalar_upper_to_WA01 hRH S W.upper
  have hLower := actualWA07_weightedScalar_face_to_WA02_WA03 hRH S W.face
  exact
    (MontgomeryTheoremPackage.montgomery_ax_wa_normal_form
      actualPrimeCountingProfile).2
      ⟨hUpper, hLower⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
