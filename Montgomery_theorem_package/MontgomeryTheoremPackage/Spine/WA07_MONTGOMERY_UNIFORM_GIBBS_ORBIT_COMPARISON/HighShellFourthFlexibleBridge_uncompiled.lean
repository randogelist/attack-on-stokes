import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthFlexibleSaving_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.KernelIdentity_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ZeroCountSquareMass_uncompiled
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
noncomputable section

open Filter

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Keep half of a positive pair-sum reserve for the real connected receiver. -/
def connectedReserveFromPair (η : ℝ) : ℝ := η / 2

theorem connectedReserveFromPair_pos {η : ℝ} (hη : 0 < η) :
    0 < connectedReserveFromPair η := by
  unfold connectedReserveFromPair
  linarith

/--
The only growth fact needed to absorb the difference between the safe complex
Wick upper model and the real-sine Wick model at an arbitrary positive reserve.

This is a theoremic asymptotic target, not a Montgomery research input.
-/
def FlexibleWickGrowthAbsorptionAt (η : ℝ) : Prop :=
  0 < η →
    ∀ C : ℝ, 0 ≤ C →
      ∃ D : ℝ, 0 ≤ D ∧
        ∃ N : ℕ, ∀ Y shell : ℕ,
          N ≤ Y →
          upperFourthActive Y shell →
          (5 / 4 : ℝ) *
              (C * (upperFourthLogWeight Y shell) ^ 2 /
                (1 + upperShellHeight Y shell)) ^ 2
            ≤
          D /
            ((1 + upperShellHeight Y shell) *
              Real.rpow (upperFourthLogWeight Y shell)
                (4 + connectedReserveFromPair η))

/--
Generic flexible pair-sum -> connected-fourth bridge.  The research input is
only the pair-sum law.  Square mass and Wick-growth absorption are theoremic
support layers.
-/
theorem flexiblePairSum_to_connected
    {η : ℝ}
    (hPair : CriticalHighShellCenteredPairSumLawAt η)
    (hSq : CriticalHighShellSquareMassLaw)
    (hAbs : FlexibleWickGrowthAbsorptionAt η) :
    CriticalHighShellFourthConnectedLawAt
      (connectedReserveFromPair η) := by
  rcases hPair with ⟨hη, C₁, hC₁, N₁, hPair⟩
  obtain ⟨C₂, hC₂, N₂, hSq⟩ := hSq
  obtain ⟨D, hD, N₃, hAbs⟩ := hAbs hη C₂ hC₂
  refine ⟨connectedReserveFromPair_pos hη,
    C₁ + D, add_nonneg hC₁ hD, max N₁ (max N₂ N₃), ?_⟩
  intro Y shell hY hActive
  have hp := hPair Y shell ((le_max_left _ _).trans hY) hActive
  have hs := hSq Y shell
    ((le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans hY)) hActive
  have ha := hAbs Y shell
    ((le_max_right N₂ N₃).trans ((le_max_right N₁ _).trans hY)) hActive
  have hV :
      upperFourthPairCoefficientSquareMass Y shell ≤
        C₂ * (upperFourthLogWeight Y shell) ^ 2 /
          (1 + upperShellHeight Y shell) := by
    rw [upperFourthPairCoefficientSquareMass_eq]
    exact hs
  have hV2 :
      (5 / 4 : ℝ) *
          (upperFourthPairCoefficientSquareMass Y shell) ^ 2
        ≤
      D /
        ((1 + upperShellHeight Y shell) *
          Real.rpow (upperFourthLogWeight Y shell)
            (4 + connectedReserveFromPair η)) := by
    have hsquare :
        (upperFourthPairCoefficientSquareMass Y shell) ^ 2 ≤
          (C₂ * (upperFourthLogWeight Y shell) ^ 2 /
            (1 + upperShellHeight Y shell)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hV 2
    exact (mul_le_mul_of_nonneg_left hsquare (by norm_num)).trans ha
  have hG :
      upperFourthPairSumGramEnergy Y shell ≤
        upperFourthPairSumWickUpper Y shell +
          C₁ /
            ((1 + upperShellHeight Y shell) *
              Real.rpow (upperFourthLogWeight Y shell) (4 + η)) := by
    unfold upperFourthCenteredPairSumEnergy at hp
    linarith
  have hM := (highShellPairSumDominatesRealFourth Y shell).trans hG
  unfold upperFourthConnectedError upperFourthWickModel
    upperFourthPairSumWickUpper at *
  rw [upperFourthPairCoefficientSquareMass_eq] at hM hV2
  have hL : 1 ≤ upperFourthLogWeight Y shell := by
    unfold upperFourthLogWeight
    linarith [abs_nonneg (Real.log (2 + upperShellHeight Y shell))]
  have hηhalf : connectedReserveFromPair η ≤ η := by
    unfold connectedReserveFromPair
    linarith
  have hpow :
      Real.rpow (upperFourthLogWeight Y shell) (4 + η) ≥
        Real.rpow (upperFourthLogWeight Y shell)
          (4 + connectedReserveFromPair η) := by
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hden :
      C₁ /
          ((1 + upperShellHeight Y shell) *
            Real.rpow (upperFourthLogWeight Y shell) (4 + η))
        ≤
      C₁ /
          ((1 + upperShellHeight Y shell) *
            Real.rpow (upperFourthLogWeight Y shell)
              (4 + connectedReserveFromPair η)) := by
    exact div_le_div_of_nonneg_left hC₁
      (by positivity)
      (mul_le_mul_of_nonneg_left hpow (by positivity))
  calc
    upperShellFourthMoment Y shell -
        (3 / 4 : ℝ) * (upperFourthCoefficientSquareMass Y shell) ^ 2
      ≤
        C₁ /
            ((1 + upperShellHeight Y shell) *
              Real.rpow (upperFourthLogWeight Y shell) (4 + η)) +
        (5 / 4 : ℝ) *
          (upperFourthCoefficientSquareMass Y shell) ^ 2 := by
            linarith
    _ ≤
        C₁ /
            ((1 + upperShellHeight Y shell) *
              Real.rpow (upperFourthLogWeight Y shell)
                (4 + connectedReserveFromPair η)) +
        D /
            ((1 + upperShellHeight Y shell) *
              Real.rpow (upperFourthLogWeight Y shell)
                (4 + connectedReserveFromPair η)) :=
      add_le_add hden hV2
    _ =
        (C₁ + D) /
          ((1 + upperShellHeight Y shell) *
            Real.rpow (upperFourthLogWeight Y shell)
              (4 + connectedReserveFromPair η)) := by ring

/--
Consequently, once flexible Wick absorption is proved, the flexible pair-sum
law is the only research input needed for the real connected-fourth law.
-/
theorem flexiblePairSumLaw_to_connectedLaw
    (hPair : CriticalHighShellCenteredPairSumFlexibleLaw)
    (hSq : CriticalHighShellSquareMassLaw)
    (hAbs : ∀ η : ℝ, FlexibleWickGrowthAbsorptionAt η) :
    CriticalHighShellFourthConnectedFlexibleLaw := by
  rcases hPair with ⟨η, hPairη⟩
  exact ⟨connectedReserveFromPair η,
    flexiblePairSum_to_connected hPairη hSq (hAbs η)⟩

/--
Final theoremic flexible bridge: once the classical square-mass law is
available, the flexible signed pair-sum law is the only analytical research
input needed for the real connected-fourth law.
-/
theorem flexiblePairSumLaw_to_connectedLaw_theoremic
    (hPair : CriticalHighShellCenteredPairSumFlexibleLaw)
    (hSq : CriticalHighShellSquareMassLaw) :
    CriticalHighShellFourthConnectedFlexibleLaw :=
  flexiblePairSumLaw_to_connectedLaw hPair hSq
    flexibleWickGrowthAbsorption

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
