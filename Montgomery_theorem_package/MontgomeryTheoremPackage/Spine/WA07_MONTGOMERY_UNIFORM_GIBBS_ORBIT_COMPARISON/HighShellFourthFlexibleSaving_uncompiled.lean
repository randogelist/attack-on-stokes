import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellPairSumEnergy_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Connected-fourth saving with an arbitrary positive logarithmic reserve eta.

The deterministic local-reproduction receiver only needs exponent strictly
larger than four; fixing exponent five is a convenient specialization.
-/
def CriticalHighShellFourthConnectedLawAt (η : ℝ) : Prop :=
  0 < η ∧
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ N : ℕ, ∀ Y shell : ℕ,
        N ≤ Y →
        upperFourthActive Y shell →
        upperFourthConnectedError Y shell ≤
          C /
            ((1 + upperShellHeight Y shell) *
              Real.rpow (upperFourthLogWeight Y shell) (4 + η))

/-- Minimal connected-fourth logarithmic-saving leaf. -/
def CriticalHighShellFourthConnectedFlexibleLaw : Prop :=
  ∃ η : ℝ, CriticalHighShellFourthConnectedLawAt η

/--
Pair-sum version with arbitrary positive logarithmic reserve.
This is the narrowest current zero-side research normal form.
-/
def CriticalHighShellCenteredPairSumLawAt (η : ℝ) : Prop :=
  0 < η ∧
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ N : ℕ, ∀ Y shell : ℕ,
        N ≤ Y →
        upperFourthActive Y shell →
        upperFourthCenteredPairSumEnergy Y shell ≤
          C /
            ((1 + upperShellHeight Y shell) *
              Real.rpow (upperFourthLogWeight Y shell) (4 + η))

/-- Minimal pair-sum logarithmic-saving leaf. -/
def CriticalHighShellCenteredPairSumFlexibleLaw : Prop :=
  ∃ η : ℝ, CriticalHighShellCenteredPairSumLawAt η

/--
The historical log^5 connected law is the eta=1 specialization of the
flexible law.
-/
theorem fixedFive_implies_flexibleConnected
    (h : CriticalHighShellFourthConnectedLaw) :
    CriticalHighShellFourthConnectedFlexibleLaw := by
  refine ⟨1, ?_⟩
  refine ⟨by norm_num, ?_⟩
  obtain ⟨C, hC, N, hN⟩ := h
  refine ⟨C, hC, N, ?_⟩
  intro Y shell hY hActive
  have hh := hN Y shell hY hActive
  simpa [Real.rpow_natCast] using hh

/--
The historical log^5 pair-sum law is likewise the eta=1 specialization.
-/
theorem fixedFive_implies_flexiblePairSum
    (h : CriticalHighShellCenteredPairSumLaw) :
    CriticalHighShellCenteredPairSumFlexibleLaw := by
  refine ⟨1, ?_⟩
  refine ⟨by norm_num, ?_⟩
  obtain ⟨C, hC, N, hN⟩ := h
  refine ⟨C, hC, N, ?_⟩
  intro Y shell hY hActive
  have hh := hN Y shell hY hActive
  simpa [Real.rpow_natCast] using hh

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
