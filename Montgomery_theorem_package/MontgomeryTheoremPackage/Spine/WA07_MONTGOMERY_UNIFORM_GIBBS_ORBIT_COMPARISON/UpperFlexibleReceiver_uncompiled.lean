import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FlexibleWickAbsorption_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualWA04Finite_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualWA04Amplitude_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Full fixed-fourth moment law with an arbitrary positive log reserve. -/
def CriticalHighShellFourthMomentLawAt (η : ℝ) : Prop :=
  0 < η ∧
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ N : ℕ, ∀ Y shell : ℕ,
        N ≤ Y →
        upperFourthActive Y shell →
        upperShellFourthMoment Y shell ≤
          C /
            ((1 + upperShellHeight Y shell) *
              Real.rpow (upperFourthLogWeight Y shell) (4 + η))

def CriticalHighShellFourthMomentFlexibleLaw : Prop :=
  ∃ η : ℝ, CriticalHighShellFourthMomentLawAt η

/--
The Wick term is theoremically absorbed at the same reserve eta by invoking
the already-proved flexible absorption estimate with input 2*eta.
-/
theorem connectedAt_to_momentAt_theoremic
    {η : ℝ}
    (hConn : CriticalHighShellFourthConnectedLawAt η)
    (hSq : CriticalHighShellSquareMassLaw) :
    CriticalHighShellFourthMomentLawAt η := by
  rcases hConn with ⟨hη, C₁, hC₁, N₁, hConn⟩
  obtain ⟨C₂, hC₂, N₂, hSq⟩ := hSq
  have hAbs :=
    flexibleWickGrowthAbsorption (2 * η)
      (by linarith : 0 < 2 * η) C₂ hC₂
  obtain ⟨D, hD, N₃, hAbs⟩ := hAbs
  refine ⟨hη, C₁ + D, add_nonneg hC₁ hD,
    max N₁ (max N₂ N₃), ?_⟩
  intro Y shell hY hActive
  have hc := hConn Y shell ((le_max_left _ _).trans hY) hActive
  have hs := hSq Y shell
    ((le_max_left N₂ N₃).trans
      ((le_max_right N₁ _).trans hY)) hActive
  have ha := hAbs Y shell
    ((le_max_right N₂ N₃).trans
      ((le_max_right N₁ _).trans hY)) hActive
  have hV2 :
      (3 / 4 : ℝ) *
          (upperFourthCoefficientSquareMass Y shell) ^ 2
        ≤
      D /
        ((1 + upperShellHeight Y shell) *
          Real.rpow (upperFourthLogWeight Y shell) (4 + η)) := by
    have hsquare :
        (upperFourthCoefficientSquareMass Y shell) ^ 2 ≤
          (C₂ * (upperFourthLogWeight Y shell) ^ 2 /
            (1 + upperShellHeight Y shell)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs 2
    have hfive :
        (5 / 4 : ℝ) *
            (upperFourthCoefficientSquareMass Y shell) ^ 2
          ≤
        (5 / 4 : ℝ) *
            (C₂ * (upperFourthLogWeight Y shell) ^ 2 /
              (1 + upperShellHeight Y shell)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsquare (by norm_num)
    have hreserve :
        connectedReserveFromPair (2 * η) = η := by
      unfold connectedReserveFromPair
      ring
    rw [hreserve] at ha
    exact
      (by
        have hthreefive :
            (3 / 4 : ℝ) *
                (upperFourthCoefficientSquareMass Y shell) ^ 2
              ≤
            (5 / 4 : ℝ) *
                (upperFourthCoefficientSquareMass Y shell) ^ 2 := by
          positivity
          nlinarith [sq_nonneg
            (upperFourthCoefficientSquareMass Y shell)]
        exact hthreefive.trans (hfive.trans ha))
  unfold upperFourthConnectedError upperFourthWickModel at hc
  calc
    upperShellFourthMoment Y shell
      =
        (upperShellFourthMoment Y shell -
          (3 / 4 : ℝ) *
            (upperFourthCoefficientSquareMass Y shell) ^ 2) +
        (3 / 4 : ℝ) *
          (upperFourthCoefficientSquareMass Y shell) ^ 2 := by ring
    _ ≤
        C₁ /
            ((1 + upperShellHeight Y shell) *
              Real.rpow (upperFourthLogWeight Y shell) (4 + η)) +
        D /
            ((1 + upperShellHeight Y shell) *
              Real.rpow (upperFourthLogWeight Y shell) (4 + η)) :=
      add_le_add hc hV2
    _ =
        (C₁ + D) /
          ((1 + upperShellHeight Y shell) *
            Real.rpow (upperFourthLogWeight Y shell) (4 + η)) := by
      ring

/-- Flexible connected fourth plus square mass gives flexible full fourth. -/
theorem connectedFlexible_to_momentFlexible_theoremic
    (hConn : CriticalHighShellFourthConnectedFlexibleLaw)
    (hSq : CriticalHighShellSquareMassLaw) :
    CriticalHighShellFourthMomentFlexibleLaw := by
  rcases hConn with ⟨η, hη⟩
  exact ⟨η, connectedAt_to_momentAt_theoremic hη hSq⟩

/-- Flexible pair-sum research law gives the full fourth-moment law. -/
theorem pairSumFlexible_to_momentFlexible_theoremic
    (hPair : CriticalHighShellCenteredPairSumFlexibleLaw)
    (hSq : CriticalHighShellSquareMassLaw) :
    CriticalHighShellFourthMomentFlexibleLaw :=
  connectedFlexible_to_momentFlexible_theoremic
    (flexiblePairSumLaw_to_connectedLaw_theoremic hPair hSq) hSq

/--
Local Fourier reproduction port at the exact flexible exponent.

For p=4, a moment reserve eta produces a shell supremum reserve eta/4 beyond
the harmonic exponent one.
-/
def FlexibleFourthLocalReproductionPort : Prop :=
  ∀ η : ℝ, CriticalHighShellFourthMomentLawAt η →
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ N : ℕ, ∀ Y shell : ℕ,
        N ≤ Y →
        upperFourthActive Y shell →
        ∀ t : ℝ,
          upperBlockY Y - 1 ≤ t →
          t ≤ upperBlockY Y + 1 →
          |(upperFourthWaveletPacket Y shell).signal t| ≤
            C /
              Real.rpow (upperFourthLogWeight Y shell)
                (1 + η / 4) +
            C / (1 + upperShellHeight Y shell) ^ 2

/--
Terminal/telescoping receiver port.

A flexible reproduced shell bound with any positive reserve is summable over
the dyadic grid.  Combined with the Li_105 terminal comparison and the literal
low-zero block, this is exactly ActualLowZeroTailClose.
-/
def FlexibleFourthSupToActualTailPort
    (hRH : RiemannHypothesis) : Prop :=
  ∀ η : ℝ, 0 < η →
    (∃ C : ℝ, 0 ≤ C ∧
      ∃ N : ℕ, ∀ Y shell : ℕ,
        N ≤ Y →
        upperFourthActive Y shell →
        ∀ t : ℝ,
          upperBlockY Y - 1 ≤ t →
          t ≤ upperBlockY Y + 1 →
          |(upperFourthWaveletPacket Y shell).signal t| ≤
            C /
              Real.rpow (upperFourthLogWeight Y shell)
                (1 + η / 4) +
            C / (1 + upperShellHeight Y shell) ^ 2) →
    ActualLowZeroTailClose

/--
Research/theoremic separation for the upper sector.

The sole analytical research input here is the flexible pair-sum law.  Square
mass is a zero-count reconnect; reproduction and terminal comparison are
deterministic/RH explicit-formula ports.
-/
theorem pairSumFlexible_to_actualTail
    (hRH : RiemannHypothesis)
    (hSq : CriticalHighShellSquareMassLaw)
    (hRepro : FlexibleFourthLocalReproductionPort)
    (hTerminal : FlexibleFourthSupToActualTailPort hRH)
    (hPair : CriticalHighShellCenteredPairSumFlexibleLaw) :
    ActualLowZeroTailClose := by
  obtain ⟨η, hMoment⟩ :=
    pairSumFlexible_to_momentFlexible_theoremic hPair hSq
  have hη : 0 < η := hMoment.1
  exact hTerminal η hη (hRepro η hMoment)

/--
Full actual WA04 assembly from the flexible pair-sum leaf.
-/
theorem pairSumFlexible_to_actual_WA04
    (hRH : RiemannHypothesis)
    (Z : CriticalZeroCountSupport)
    (hSq : CriticalHighShellSquareMassLaw)
    (hRepro : FlexibleFourthLocalReproductionPort)
    (hTerminal : FlexibleFourthSupToActualTailPort hRH)
    (hPair : CriticalHighShellCenteredPairSumFlexibleLaw) :
    WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.Holds
      actualPrimeCountingProfile :=
  actualLowZeroData_to_WA04
    actualLowZeroBlockBound
    (criticalZeroSupport_to_actualLowZeroAmplitudeUpper Z)
    (pairSumFlexible_to_actualTail hRH hSq hRepro hTerminal hPair)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
