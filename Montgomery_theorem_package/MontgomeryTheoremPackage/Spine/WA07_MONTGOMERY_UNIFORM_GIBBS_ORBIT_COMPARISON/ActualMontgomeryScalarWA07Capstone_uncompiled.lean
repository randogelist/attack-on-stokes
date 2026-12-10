import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualMontgomeryExactDiniCofinalEntropyCapstone_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellCanonicalDiniRatio_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreChenGain_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Scalar normal form of the current sharp WA07 research content.

Upper:
  one canonical normalized Dini ratio tends to zero.

Face:
  one canonical Chen gain is unbounded cofinally after choosing a larger
  slack and finite coefficient budget.
-/
structure ActualWA07ScalarResearchContent : Prop where
  upper : CriticalHighShellCanonicalDiniRatioLaw
  face : CanonicalFaceCoreCofinalChenGain

/-- Scalar research content is exactly enough to recover the current sharp payload. -/
theorem scalarResearchContent_to_exactDiniCofinalEntropy
    (W : ActualWA07ScalarResearchContent) :
    ActualWA07ExactDiniCofinalEntropyResearchContent :=
  { upper := canonicalRatio_to_exactPairDini W.upper
    face := cofinalChenGain_to_cofinalEntropyGap W.face }

/-- The current sharp payload conversely induces the scalar normal form. -/
theorem exactDiniCofinalEntropy_to_scalarResearchContent
    (W : ActualWA07ExactDiniCofinalEntropyResearchContent) :
    ActualWA07ScalarResearchContent :=
  { upper := exactPairDini_to_canonicalRatio W.upper
    face := cofinalEntropyGap_to_cofinalChenGain W.face }

/-- Exact equivalence of the two presentations. -/
theorem scalarResearchContent_iff_exactDiniCofinalEntropy :
    ActualWA07ScalarResearchContent ↔
      ActualWA07ExactDiniCofinalEntropyResearchContent := by
  constructor
  · exact scalarResearchContent_to_exactDiniCofinalEntropy
  · exact exactDiniCofinalEntropy_to_scalarResearchContent

/--
Scalar-normal-form conditional Montgomery capstone.
-/
theorem ACTUAL_MONTGOMERY_FROM_SCALAR_WA07
    (hRH : RiemannHypothesis)
    (S : ActualWA07DiniDiagonalSupport hRH)
    (W : ActualWA07ScalarResearchContent) :
    MontgomeryMaximalPNT actualPrimeCountingProfile :=
  ACTUAL_MONTGOMERY_FROM_EXACT_DINI_COFINAL_ENTROPY_WA07
    hRH S (scalarResearchContent_to_exactDiniCofinalEntropy W)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
