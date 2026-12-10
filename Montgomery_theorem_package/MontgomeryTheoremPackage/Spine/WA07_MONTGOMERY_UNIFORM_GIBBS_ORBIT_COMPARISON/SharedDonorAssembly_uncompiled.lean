import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairSumKroneckerBridge_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairSumExactCollision_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthFlexibleSaving_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Shared-donor reconstruction of the optimized centered pair-sum law.

The same logarithmic Kronecker face donor removes all non-Wick exact pair
collisions; the only additional upper research input is nonzero-frequency
mixing.
-/
theorem faceKronecker_and_nonzeroMixing_to_flexiblePairSum
    (hFace : CanonicalFaceKroneckerLogarithmicLI)
    (hMix : CriticalHighShellNonzeroPairMixingFlexibleLaw) :
    CriticalHighShellCenteredPairSumFlexibleLaw := by
  rcases hMix with ⟨η, hMixη⟩
  refine ⟨η, ?_⟩
  exact nonzeroMixing_to_centeredPairSum
    pairSumRigidExactCollisionBound
    (kroneckerFaceLI_to_upperPairSumRigidity hFace)
    hMixη

/--
Equivalent expanded form using the historical bridge names.
-/
theorem sharedFaceDonor_upper_reconstruction
    (hBridge : KroneckerFaceLIToUpperPairSumRigidity)
    (hExact : PairSumRigidExactCollisionBound)
    (hFace : CanonicalFaceKroneckerLogarithmicLI)
    (hMix : CriticalHighShellNonzeroPairMixingFlexibleLaw) :
    CriticalHighShellCenteredPairSumFlexibleLaw := by
  rcases hMix with ⟨η, hMixη⟩
  exact ⟨η,
    faceLI_and_nonzeroMixing_to_centeredPairSum
      hBridge hExact hFace hMixη⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
