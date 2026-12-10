import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthFlexibleSaving_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

def upperArithmeticScale (Y : ℕ) : ℝ :=
  Real.exp (upperBlockY Y)

def QuantitativeGowersSlack (ε : ℝ) : Prop :=
  0 < ε ∧ ε < (1 / 8 : ℝ)

def upperFourthGowersCovered
    (ε : ℝ) (Y shell : ℕ) : Prop :=
  upperShellHeight Y shell ≤
    Real.rpow (upperArithmeticScale Y) ((3 / 8 : ℝ) - ε)

def upperFourthTransitionActive
    (ε : ℝ) (Y shell : ℕ) : Prop :=
  upperFourthActive Y shell ∧
    Real.rpow (upperArithmeticScale Y) ((3 / 8 : ℝ) - ε) <
      upperShellHeight Y shell

def CriticalHighShellCenteredPairSumLongRangeLawAt
    (ε η : ℝ) : Prop :=
  QuantitativeGowersSlack ε ∧ 0 < η ∧
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ N : ℕ, ∀ Y shell : ℕ,
        N ≤ Y →
        upperFourthActive Y shell →
        upperFourthGowersCovered ε Y shell →
        upperFourthCenteredPairSumEnergy Y shell ≤
          C /
            ((1 + upperShellHeight Y shell) *
              Real.rpow (upperFourthLogWeight Y shell) (4 + η))

def CriticalHighShellCenteredPairSumTransitionLawAt
    (ε η : ℝ) : Prop :=
  QuantitativeGowersSlack ε ∧ 0 < η ∧
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ N : ℕ, ∀ Y shell : ℕ,
        N ≤ Y →
        upperFourthTransitionActive ε Y shell →
        upperFourthCenteredPairSumEnergy Y shell ≤
          C /
            ((1 + upperShellHeight Y shell) *
              Real.rpow (upperFourthLogWeight Y shell) (4 + η))

def CriticalHighShellCenteredPairSumTransitionLaw : Prop :=
  ∃ ε η : ℝ,
    CriticalHighShellCenteredPairSumTransitionLawAt ε η

/--
Open transport target suggested by quantitative Gowers uniformity.

The published quantitative Gowers theorems do not directly imply this
fluctuation-scale connected pair-sum estimate: an additional exact
model/Wick subtraction and signed multi-shift aggregation bridge is required.
Thus this is NOT classified as a completed literature reconnect.
-/
def QuantitativeGowersLongRangePort : Prop :=
  ∀ ε : ℝ, QuantitativeGowersSlack ε →
    ∀ η : ℝ, 0 < η →
      CriticalHighShellCenteredPairSumLongRangeLawAt ε η

/-- Restrict a flexible law to a smaller logarithmic reserve. -/
theorem pairSumLawAt_mono
    {η η' : ℝ} (hη' : 0 < η') (hle : η' ≤ η)
    (h : CriticalHighShellCenteredPairSumLawAt η) :
    CriticalHighShellCenteredPairSumLawAt η' := by
  rcases h with ⟨hη, C, hC, N, hN⟩
  refine ⟨hη', C, hC, N, ?_⟩
  intro Y shell hY hActive
  have hb := hN Y shell hY hActive
  have hL : 1 ≤ upperFourthLogWeight Y shell := by
    unfold upperFourthLogWeight
    linarith [abs_nonneg (Real.log (2 + upperShellHeight Y shell))]
  have hp :
      Real.rpow (upperFourthLogWeight Y shell) (4 + η') ≤
        Real.rpow (upperFourthLogWeight Y shell) (4 + η) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hdenpos :
      0 < (1 + upperShellHeight Y shell) *
        Real.rpow (upperFourthLogWeight Y shell) (4 + η') := by
    positivity
  exact hb.trans (div_le_div_of_nonneg_left hC hdenpos
    (mul_le_mul_of_nonneg_left hp (by positivity)))

/--
Long-range and transition estimates at the same reserve give the full law.
-/
theorem longRange_and_transition_sameReserve_to_full
    {ε η : ℝ}
    (hLong : CriticalHighShellCenteredPairSumLongRangeLawAt ε η)
    (hTrans : CriticalHighShellCenteredPairSumTransitionLawAt ε η) :
    CriticalHighShellCenteredPairSumLawAt η := by
  rcases hLong with ⟨hε, hη, C₁, hC₁, N₁, hLong⟩
  rcases hTrans with ⟨_hε, _hη, C₂, hC₂, N₂, hTrans⟩
  refine ⟨hη, C₁ + C₂, add_nonneg hC₁ hC₂, max N₁ N₂, ?_⟩
  intro Y shell hY hActive
  have hN₁ : N₁ ≤ Y := (le_max_left N₁ N₂).trans hY
  have hN₂ : N₂ ≤ Y := (le_max_right N₁ N₂).trans hY
  by_cases hc : upperFourthGowersCovered ε Y shell
  · have hb := hLong Y shell hN₁ hActive hc
    have hden : 0 < (1 + upperShellHeight Y shell) *
        Real.rpow (upperFourthLogWeight Y shell) (4 + η) := by
      positivity
    exact hb.trans (div_le_div_of_nonneg_right (by linarith) hden.le)
  · have ht : upperFourthTransitionActive ε Y shell := by
      exact ⟨hActive, lt_of_not_ge hc⟩
    have hb := hTrans Y shell hN₂ ht
    have hden : 0 < (1 + upperShellHeight Y shell) *
        Real.rpow (upperFourthLogWeight Y shell) (4 + η) := by
      positivity
    exact hb.trans (div_le_div_of_nonneg_right (by linarith) hden.le)

/--
With the literature port available at every positive reserve, one transition
law is the only remaining upper research input.
-/
theorem quantitativeGowersPort_and_transition_to_full
    (hPort : QuantitativeGowersLongRangePort)
    {ε η : ℝ}
    (hTrans : CriticalHighShellCenteredPairSumTransitionLawAt ε η) :
    CriticalHighShellCenteredPairSumFlexibleLaw := by
  rcases hTrans with ⟨hε, hη, C, hC, N, hT⟩
  have hLong := hPort ε hε η hη
  refine ⟨η, ?_⟩
  exact longRange_and_transition_sameReserve_to_full hLong
    ⟨hε, hη, C, hC, N, hT⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
