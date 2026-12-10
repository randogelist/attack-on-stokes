import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualMontgomeryDiniDiagonalCapstone_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellCanonicalDiniRatio_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreSparseHybrid_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CofinalHeightPrimeReceivers_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Theorem-port support for the hybrid sparse face route.

The research content does not choose one Diophantine mechanism globally.
At each selected height it may use either:
  * bounded independence + Gonek--Montgomery localization; or
  * compatible dependencies + Chen localization.
-/
structure ActualWA07HybridScalarSupport
    (hRH : RiemannHypothesis) : Type where
  base : ActualWA07DiniDiagonalSupport hRH
  gmSparse : QuantitativeGMFaceCoreSparseIndependentPort
  chenSparse : QuantitativeChenFaceCoreSparseBudgetPort

/-- Sharp prepared hybrid scalar research content. -/
structure ActualWA07HybridScalarResearchContent : Prop where
  upper : CriticalHighShellCanonicalDiniRatioLaw
  face : CanonicalFaceCoreSparseHybridScalarLaw

theorem actualWA07_hybridScalar_upper_to_WA01
    (hRH : RiemannHypothesis)
    (S : ActualWA07HybridScalarSupport hRH)
    (hUpper : CriticalHighShellCanonicalDiniRatioLaw) :
    WA_MONTGOMERY_UNIFORM_BOUNDARY actualPrimeCountingProfile := by
  have hExact : CriticalHighShellExactPairDiniLaw :=
    canonicalRatio_to_exactPairDini hUpper
  have hDini : CriticalHighShellCenteredPairSumDiniLaw :=
    exactPairDini_iff_envelopeDini.mp hExact
  exact actualWA07_diniDiagonal_upper_to_WA01 hRH S.base hDini

theorem actualWA07_hybridScalar_face_to_recurrence
    (hRH : RiemannHypothesis)
    (S : ActualWA07HybridScalarSupport hRH)
    (hFace : CanonicalFaceCoreSparseHybridScalarLaw) :
    CofinalHeightPositiveFaceRecurrence := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.base.zeroCountPort hRH
  have hAsym : FaceCoreAsymptotics :=
    criticalZeroSupport_to_faceCoreAsymptotics S.base.coreLimits Z
  exact sparseHybrid_to_cofinalHeightRecurrence
    hAsym S.gmSparse S.chenSparse hFace

theorem actualWA07_hybridScalar_face_to_WA02_WA03
    (hRH : RiemannHypothesis)
    (S : ActualWA07HybridScalarSupport hRH)
    (hFace : CanonicalFaceCoreSparseHybridScalarLaw) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds actualPrimeCountingProfile ∧
      WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds actualPrimeCountingProfile := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.base.zeroCountPort hRH
  have hRec :=
    actualWA07_hybridScalar_face_to_recurrence hRH S hFace
  have hMass := criticalZeroSupport_to_splineFaceMassSharpLower Z
  exact
    ⟨cofinalHeightRecurrence_to_actual_WA02
        hRH hMass S.base.li81.1 faceLowerCriticalScaleCalibrationCofinal
        faceBlockPrimeCofinality faceBlockTimeLower hRec,
      cofinalHeightRecurrence_to_actual_WA03
        hRH hMass S.base.li81.2 faceNegativeTripleCriticalScaleCalibrationCofinal
        faceTripleBlockPrimeCofinality faceBlockTimeLower hRec⟩

/--
Hybrid-scalar conditional Montgomery capstone.

The face research field is weaker than either sparse mechanism separately:
each selected height may use whichever finite approximation theorem gives the
smaller admissible cost.
-/
theorem ACTUAL_MONTGOMERY_FROM_HYBRID_SCALAR_WA07
    (hRH : RiemannHypothesis)
    (S : ActualWA07HybridScalarSupport hRH)
    (W : ActualWA07HybridScalarResearchContent) :
    MontgomeryMaximalPNT actualPrimeCountingProfile := by
  have hUpper := actualWA07_hybridScalar_upper_to_WA01 hRH S W.upper
  have hLower := actualWA07_hybridScalar_face_to_WA02_WA03 hRH S W.face
  exact
    (MontgomeryTheoremPackage.montgomery_ax_wa_normal_form
      actualPrimeCountingProfile).2
      ⟨hUpper, hLower⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
