import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualMontgomeryDiniDiagonalCapstone_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellCanonicalDiniRatio_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreSparseWeightedBudget_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CofinalHeightPrimeReceivers_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Theorem-port support for the sparse-scalar WA07 route.

The sparse Chen theorem reconstruction is support, not research content.
All upper/zero-count/Li81 support is inherited from the exact Dini package.
-/
structure ActualWA07SparseScalarSupport
    (hRH : RiemannHypothesis) : Type where
  base : ActualWA07DiniDiagonalSupport hRH
  chenSparse : QuantitativeChenFaceCoreSparseBudgetPort

/--
Sparse scalar research content.

Upper:
  canonical positive-part pair Dini ratio tends to zero.

Face:
  after selecting a critical-time slack, a cofinal sequence of heights admits
  a sparse set of retained zero coordinates and finite Fourier budgets whose
  total Chen cost is o((log T)^2).
-/
structure ActualWA07SparseScalarResearchContent : Prop where
  upper : CriticalHighShellCanonicalDiniRatioLaw
  face : CanonicalFaceCoreSparseScalarCostLaw

/-- Canonical upper scalar law supplies the actual uniform boundary. -/
theorem actualWA07_sparseScalar_upper_to_WA01
    (hRH : RiemannHypothesis)
    (S : ActualWA07SparseScalarSupport hRH)
    (hUpper : CriticalHighShellCanonicalDiniRatioLaw) :
    WA_MONTGOMERY_UNIFORM_BOUNDARY actualPrimeCountingProfile := by
  have hExact : CriticalHighShellExactPairDiniLaw :=
    canonicalRatio_to_exactPairDini hUpper
  have hDini : CriticalHighShellCenteredPairSumDiniLaw :=
    exactPairDini_iff_envelopeDini.mp hExact
  exact actualWA07_diniDiagonal_upper_to_WA01 hRH S.base hDini

/-- Sparse scalar face law supplies the cofinal-height recurrence. -/
theorem actualWA07_sparseScalar_face_to_recurrence
    (hRH : RiemannHypothesis)
    (S : ActualWA07SparseScalarSupport hRH)
    (hFace : CanonicalFaceCoreSparseScalarCostLaw) :
    CofinalHeightPositiveFaceRecurrence := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.base.zeroCountPort hRH
  have hAsym : FaceCoreAsymptotics :=
    criticalZeroSupport_to_faceCoreAsymptotics S.base.coreLimits Z
  exact sparseScalarCost_to_cofinalHeightRecurrence
    hAsym S.chenSparse hFace

/-- Sparse scalar face law supplies both actual lower recurrence interfaces. -/
theorem actualWA07_sparseScalar_face_to_WA02_WA03
    (hRH : RiemannHypothesis)
    (S : ActualWA07SparseScalarSupport hRH)
    (hFace : CanonicalFaceCoreSparseScalarCostLaw) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds actualPrimeCountingProfile ∧
      WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds actualPrimeCountingProfile := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.base.zeroCountPort hRH
  have hRec :=
    actualWA07_sparseScalar_face_to_recurrence hRH S hFace
  have hMass := criticalZeroSupport_to_splineFaceMassSharpLower Z
  exact
    ⟨cofinalHeightRecurrence_to_actual_WA02
        hRH hMass S.base.li81.1 faceLowerCriticalScaleCalibrationCofinal
        faceBlockPrimeCofinality faceBlockTimeLower hRec,
      cofinalHeightRecurrence_to_actual_WA03
        hRH hMass S.base.li81.2 faceNegativeTripleCriticalScaleCalibrationCofinal
        faceTripleBlockPrimeCofinality faceBlockTimeLower hRec⟩

/--
Sparse-scalar conditional Montgomery capstone.

Face arithmetic is imposed only on the retained coordinate subset selected by
the sparse Fourier budget.  Coordinates with budget zero are paid
deterministically and need no relation or small-divisor hypothesis.
-/
theorem ACTUAL_MONTGOMERY_FROM_SPARSE_SCALAR_WA07
    (hRH : RiemannHypothesis)
    (S : ActualWA07SparseScalarSupport hRH)
    (W : ActualWA07SparseScalarResearchContent) :
    MontgomeryMaximalPNT actualPrimeCountingProfile := by
  have hUpper := actualWA07_sparseScalar_upper_to_WA01 hRH S W.upper
  have hLower := actualWA07_sparseScalar_face_to_WA02_WA03 hRH S W.face
  exact
    (MontgomeryTheoremPackage.montgomery_ax_wa_normal_form
      actualPrimeCountingProfile).2
      ⟨hUpper, hLower⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
