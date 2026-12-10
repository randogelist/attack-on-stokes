import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellPairSumEnergy_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.KernelIdentity_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualWA04Finite_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualWA04Amplitude_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Second logarithmic weight attached to one fixed-fourth dyadic shell.

Asymptotically this is log log h.
-/
def upperFourthSecondLogWeight (Y shell : ℕ) : ℝ :=
  1 + |Real.log (upperFourthLogWeight Y shell)|

theorem upperFourthSecondLogWeight_pos (Y shell : ℕ) :
    0 < upperFourthSecondLogWeight Y shell := by
  unfold upperFourthSecondLogWeight
  positivity

/--
Weaker centered pair-sum research law.

Compared with the current flexible positive-log-reserve law
  1/[h log^(4+eta) h],
this asks only for the borderline iterated-log reserve
  1/[h log^4 h (log log h)^4].

After fourth-root local reproduction this becomes
  1/[log h log log h].
Its dyadic sum grows only like log log of the terminal logarithmic scale,
which is o((log H)^2), exactly enough for WA04.
-/
def CriticalHighShellCenteredPairSumDoubleLogLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      upperFourthCenteredPairSumEnergy Y shell ≤
        C /
          ((1 + upperShellHeight Y shell) *
            (upperFourthLogWeight Y shell) ^ 4 *
            (upperFourthSecondLogWeight Y shell) ^ 4)

/-- Full connected-fourth version of the same double-log reserve. -/
def CriticalHighShellFourthConnectedDoubleLogLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      upperFourthConnectedError Y shell ≤
        C /
          ((1 + upperShellHeight Y shell) *
            (upperFourthLogWeight Y shell) ^ 4 *
            (upperFourthSecondLogWeight Y shell) ^ 4)

/-- Full fourth moment version of the double-log reserve. -/
def CriticalHighShellFourthMomentDoubleLogLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      upperShellFourthMoment Y shell ≤
        C /
          ((1 + upperShellHeight Y shell) *
            (upperFourthLogWeight Y shell) ^ 4 *
            (upperFourthSecondLogWeight Y shell) ^ 4)

/--
Elementary/theoremic growth port: the Wick model is negligible relative to
the double-log budget.
-/
def DoubleLogWickAbsorption : Prop :=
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
            (upperFourthLogWeight Y shell) ^ 4 *
            (upperFourthSecondLogWeight Y shell) ^ 4)

/--
Pair-sum law plus square mass and elementary Wick absorption gives the real
connected fourth law at the same double-log reserve.
-/
theorem pairSumDoubleLog_to_connectedDoubleLog
    (hPair : CriticalHighShellCenteredPairSumDoubleLogLaw)
    (hSq : CriticalHighShellSquareMassLaw)
    (hAbs : DoubleLogWickAbsorption) :
    CriticalHighShellFourthConnectedDoubleLogLaw := by
  obtain ⟨C₁, hC₁, N₁, hPair⟩ := hPair
  obtain ⟨C₂, hC₂, N₂, hSq⟩ := hSq
  obtain ⟨D, hD, N₃, hAbs⟩ := hAbs C₂ hC₂
  refine ⟨C₁ + D, add_nonneg hC₁ hD, max N₁ (max N₂ N₃), ?_⟩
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
          (upperFourthLogWeight Y shell) ^ 4 *
          (upperFourthSecondLogWeight Y shell) ^ 4) := by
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
              (upperFourthLogWeight Y shell) ^ 4 *
              (upperFourthSecondLogWeight Y shell) ^ 4) := by
    unfold upperFourthCenteredPairSumEnergy at hp
    linarith
  have hM := (highShellPairSumDominatesRealFourth Y shell).trans hG
  unfold upperFourthConnectedError upperFourthWickModel
    upperFourthPairSumWickUpper at *
  rw [upperFourthPairCoefficientSquareMass_eq] at hM hV2
  calc
    upperShellFourthMoment Y shell -
        (3 / 4 : ℝ) * (upperFourthCoefficientSquareMass Y shell) ^ 2
      ≤
        C₁ /
            ((1 + upperShellHeight Y shell) *
              (upperFourthLogWeight Y shell) ^ 4 *
              (upperFourthSecondLogWeight Y shell) ^ 4) +
        (5 / 4 : ℝ) *
          (upperFourthCoefficientSquareMass Y shell) ^ 2 := by
            linarith
    _ ≤
        C₁ /
            ((1 + upperShellHeight Y shell) *
              (upperFourthLogWeight Y shell) ^ 4 *
              (upperFourthSecondLogWeight Y shell) ^ 4) +
        D /
            ((1 + upperShellHeight Y shell) *
              (upperFourthLogWeight Y shell) ^ 4 *
              (upperFourthSecondLogWeight Y shell) ^ 4) :=
      add_le_add_left hV2 _
    _ =
        (C₁ + D) /
          ((1 + upperShellHeight Y shell) *
            (upperFourthLogWeight Y shell) ^ 4 *
            (upperFourthSecondLogWeight Y shell) ^ 4) := by ring

/--
Connected double-log law plus square mass and Wick absorption gives the full
fourth-moment double-log law.
-/
theorem connectedDoubleLog_to_momentDoubleLog
    (hConn : CriticalHighShellFourthConnectedDoubleLogLaw)
    (hSq : CriticalHighShellSquareMassLaw)
    (hAbs : DoubleLogWickAbsorption) :
    CriticalHighShellFourthMomentDoubleLogLaw := by
  obtain ⟨C₁, hC₁, N₁, hConn⟩ := hConn
  obtain ⟨C₂, hC₂, N₂, hSq⟩ := hSq
  obtain ⟨D, hD, N₃, hAbs⟩ := hAbs C₂ hC₂
  refine ⟨C₁ + D, add_nonneg hC₁ hD, max N₁ (max N₂ N₃), ?_⟩
  intro Y shell hY hActive
  have hc := hConn Y shell ((le_max_left _ _).trans hY) hActive
  have hs := hSq Y shell
    ((le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans hY)) hActive
  have ha := hAbs Y shell
    ((le_max_right N₂ N₃).trans ((le_max_right N₁ _).trans hY)) hActive
  have hWick :
      (3 / 4 : ℝ) * (upperFourthCoefficientSquareMass Y shell) ^ 2 ≤
        D /
          ((1 + upperShellHeight Y shell) *
            (upperFourthLogWeight Y shell) ^ 4 *
            (upperFourthSecondLogWeight Y shell) ^ 4) := by
    have hsquare :
        (upperFourthCoefficientSquareMass Y shell) ^ 2 ≤
          (C₂ * (upperFourthLogWeight Y shell) ^ 2 /
            (1 + upperShellHeight Y shell)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs 2
    have h35 :
        (3 / 4 : ℝ) * (upperFourthCoefficientSquareMass Y shell) ^ 2 ≤
          (5 / 4 : ℝ) * (upperFourthCoefficientSquareMass Y shell) ^ 2 := by
      nlinarith [sq_nonneg (upperFourthCoefficientSquareMass Y shell)]
    exact h35.trans
      ((mul_le_mul_of_nonneg_left hsquare (by norm_num)).trans ha)
  unfold upperFourthConnectedError upperFourthWickModel at hc
  calc
    upperShellFourthMoment Y shell
      =
        (upperShellFourthMoment Y shell -
          (3 / 4 : ℝ) * (upperFourthCoefficientSquareMass Y shell) ^ 2) +
        (3 / 4 : ℝ) * (upperFourthCoefficientSquareMass Y shell) ^ 2 := by ring
    _ ≤
        C₁ /
          ((1 + upperShellHeight Y shell) *
            (upperFourthLogWeight Y shell) ^ 4 *
            (upperFourthSecondLogWeight Y shell) ^ 4) +
        D /
          ((1 + upperShellHeight Y shell) *
            (upperFourthLogWeight Y shell) ^ 4 *
            (upperFourthSecondLogWeight Y shell) ^ 4) :=
      add_le_add hc hWick
    _ =
        (C₁ + D) /
          ((1 + upperShellHeight Y shell) *
            (upperFourthLogWeight Y shell) ^ 4 *
            (upperFourthSecondLogWeight Y shell) ^ 4) := by ring

/--
Local reproduction port for the double-log fourth-moment law.
-/
def DoubleLogFourthLocalReproductionPort : Prop :=
  CriticalHighShellFourthMomentDoubleLogLaw →
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ N : ℕ, ∀ Y shell : ℕ,
        N ≤ Y →
        upperFourthActive Y shell →
        ∀ t : ℝ,
          upperBlockY Y - 1 ≤ t →
          t ≤ upperBlockY Y + 1 →
          |(upperFourthWaveletPacket Y shell).signal t| ≤
            C /
              (upperFourthLogWeight Y shell *
                upperFourthSecondLogWeight Y shell) +
            C / (1 + upperShellHeight Y shell) ^ 2

/--
Terminal receiver at the actual WA04 normalization.

The dyadic sum of
  1/[log h log log h]
is O(log log of the terminal log scale), hence O(log H) when the starting
height is H=log Y.  Since WA04 normalizes by (log H)^2, this is negligible.

This is strictly weaker than demanding an absolutely summable/o(1) high tail.
-/
def DoubleLogFourthSupToActualTailPort
    (hRH : RiemannHypothesis) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      ∀ t : ℝ,
        upperBlockY Y - 1 ≤ t →
        t ≤ upperBlockY Y + 1 →
        |(upperFourthWaveletPacket Y shell).signal t| ≤
          C /
            (upperFourthLogWeight Y shell *
              upperFourthSecondLogWeight Y shell) +
          C / (1 + upperShellHeight Y shell) ^ 2) →
    ActualLowZeroTailClose

/--
Double-log pair-sum research law gives the actual WA04 interface.
-/
theorem pairSumDoubleLog_to_actual_WA04
    (hRH : RiemannHypothesis)
    (Z : CriticalZeroCountSupport)
    (hSq : CriticalHighShellSquareMassLaw)
    (hAbs : DoubleLogWickAbsorption)
    (hRepro : DoubleLogFourthLocalReproductionPort)
    (hTerminal : DoubleLogFourthSupToActualTailPort hRH)
    (hPair : CriticalHighShellCenteredPairSumDoubleLogLaw) :
    WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.Holds
      actualPrimeCountingProfile := by
  have hConn :=
    pairSumDoubleLog_to_connectedDoubleLog hPair hSq hAbs
  have hMoment :=
    connectedDoubleLog_to_momentDoubleLog hConn hSq hAbs
  have hTail := hTerminal (hRepro hMoment)
  exact actualLowZeroData_to_WA04
    actualLowZeroBlockBound
    (criticalZeroSupport_to_actualLowZeroAmplitudeUpper Z)
    hTail

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
