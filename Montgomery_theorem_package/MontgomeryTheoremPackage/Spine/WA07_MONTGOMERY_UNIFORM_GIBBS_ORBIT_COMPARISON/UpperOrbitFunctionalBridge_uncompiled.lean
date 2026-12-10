import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.UpperOrbitFunctional_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthFlexibleSaving_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Once the finite block identity and the independent-phase torus upper bound are
proved, an orbit-functional logarithmic reserve immediately supplies the
existing centered pair-sum reserve.

No additional research estimate is used in this bridge.
-/
theorem orbitFunctionalLaw_to_pairSumLawAt
    {η : ℝ}
    (hBlock : UpperOrbitTestBlockIdentity)
    (hTorus : UpperTorusFourthWickComparison)
    (hOrbit : CriticalHighShellOrbitFunctionalLawAt η) :
    CriticalHighShellCenteredPairSumLawAt η := by
  rcases hOrbit with ⟨hη, C, hC, N, hBound⟩
  refine ⟨hη, C, hC, N, ?_⟩
  intro Y shell hY hActive
  have hb := hBound Y shell hY hActive
  have hblock := hBlock Y shell
  have htorus := hTorus Y shell
  unfold upperFourthOrbitConnectedError at hb
  unfold FiniteOrbitTest.discrepancy at hb
  rw [Complex.sub_re, hblock] at hb
  unfold upperFourthExactTorusFourth at htorus
  unfold upperFourthCenteredPairSumEnergy
  linarith

/-- Existential flexible form. -/
theorem orbitFunctionalFlexible_to_pairSumFlexible
    (hBlock : UpperOrbitTestBlockIdentity)
    (hTorus : UpperTorusFourthWickComparison)
    (hOrbit : CriticalHighShellOrbitFunctionalFlexibleLaw) :
    CriticalHighShellCenteredPairSumFlexibleLaw := by
  rcases hOrbit with ⟨η, hη⟩
  exact ⟨η, orbitFunctionalLaw_to_pairSumLawAt hBlock hTorus hη⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
