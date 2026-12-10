import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthFlexibleSaving_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Banks pair-sum phase parameter attached to one WA07 shell.

Taking the Banks pair height comparable to 4h gives
  exp(i B Delta) = (4h)^(i alpha Delta)
with alpha=B/log(4h).
-/
def upperBanksPairSumAlpha (Y shell : ℕ) : ℝ :=
  upperBlockY Y /
    Real.log (4 * (1 + upperShellHeight Y shell))

/--
WA07 centered pair statistic in Banks' natural weighted normalization.

The factor (1+h)/log^3(h) removes the natural pair-sum correlation size.
-/
def upperBanksNormalizedConnectedG2 (Y shell : ℕ) : ℝ :=
  (1 + upperShellHeight Y shell) *
      max 0 (upperFourthCenteredPairSumEnergy Y shell) /
    (upperFourthLogWeight Y shell) ^ 3

/--
Exact denominator representing the seven-log Banks scale without introducing
an avoidable rpow-add normalization lemma:

  log^3 * log^(4+eta) = log^(7+eta).
-/
def upperBanksPoissonDenominator (η : ℝ) (Y shell : ℕ) : ℝ :=
  (upperFourthLogWeight Y shell) ^ 3 *
    Real.rpow (upperFourthLogWeight Y shell) (4 + η)

/--
Quantitative weighted Banks-pair-sum Poisson law on the whole active H4 grid.

This is a clean structured donor, stronger than the exact Dini semantic leaf.
-/
def CriticalBanksWA07PairSumPoissonLawAt (η : ℝ) : Prop :=
  0 < η ∧
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ N : ℕ, ∀ Y shell : ℕ,
        N ≤ Y →
        upperFourthActive Y shell →
        upperBanksNormalizedConnectedG2 Y shell ≤
          C / upperBanksPoissonDenominator η Y shell

def CriticalBanksWA07PairSumPoissonLogSaving : Prop :=
  ∃ η : ℝ, CriticalBanksWA07PairSumPoissonLawAt η

theorem upperBanksPoissonDenominator_pos
    (η : ℝ) (Y shell : ℕ) :
    0 < upperBanksPoissonDenominator η Y shell := by
  unfold upperBanksPoissonDenominator
  have hL : 0 < upperFourthLogWeight Y shell := by
    unfold upperFourthLogWeight
    positivity
  exact mul_pos (pow_pos hL 3) (Real.rpow_pos_of_pos hL _)

/--
Finite normalization theorem: the Banks-style seven-log law and the existing
flexible centered-pair law are exactly equivalent at fixed eta.
-/
theorem banksPairSumPoissonLawAt_iff_flexiblePairSumAt (η : ℝ) :
    CriticalBanksWA07PairSumPoissonLawAt η ↔
      CriticalHighShellCenteredPairSumLawAt η := by
  constructor
  · rintro ⟨hη, C, hC, N, hB⟩
    refine ⟨hη, C, hC, N, ?_⟩
    intro Y shell hY hActive
    have hb := hB Y shell hY hActive
    let L := upperFourthLogWeight Y shell
    let d := 1 + upperShellHeight Y shell
    let E := upperFourthCenteredPairSumEnergy Y shell
    have hL : 0 < L := by
      dsimp [L, upperFourthLogWeight]
      positivity
    have hd : 0 < d := by dsimp [d]; positivity
    have hR : 0 < Real.rpow L (4 + η) :=
      Real.rpow_pos_of_pos hL _
    have hden : 0 < L ^ 3 * Real.rpow L (4 + η) :=
      mul_pos (pow_pos hL 3) hR
    change d * max 0 E / L ^ 3 ≤
      C / (L ^ 3 * Real.rpow L (4 + η)) at hb
    have hL3 : 0 < L ^ 3 := pow_pos hL 3
    have hb1 :
        d * max 0 E ≤ C / Real.rpow L (4 + η) := by
      rw [div_le_iff₀ hL3] at hb
      calc
        d * max 0 E
          ≤ (C / (L ^ 3 * Real.rpow L (4 + η))) * L ^ 3 := hb
        _ = C / Real.rpow L (4 + η) := by
          field_simp [hL3.ne', hR.ne']
          ring
    have hmax :
        max 0 E ≤ C / (d * Real.rpow L (4 + η)) := by
      rw [div_le_iff₀ (mul_pos hd hR)]
      have hm := mul_le_mul_of_nonneg_right hb1 hR.le
      calc
        max 0 E * (d * Real.rpow L (4 + η))
          = (d * max 0 E) * Real.rpow L (4 + η) := by ring
        _ ≤ (C / Real.rpow L (4 + η)) *
            Real.rpow L (4 + η) := hm
        _ = C := by field_simp [hR.ne']
    have hE : E ≤ max 0 E := le_max_right _ _
    dsimp [E, d, L] at hE hmax ⊢
    exact hE.trans hmax
  · rintro ⟨hη, C, hC, N, hPair⟩
    refine ⟨hη, C, hC, N, ?_⟩
    intro Y shell hY hActive
    have hp := hPair Y shell hY hActive
    let L := upperFourthLogWeight Y shell
    let d := 1 + upperShellHeight Y shell
    let E := upperFourthCenteredPairSumEnergy Y shell
    have hL : 0 < L := by
      dsimp [L, upperFourthLogWeight]
      positivity
    have hd : 0 < d := by dsimp [d]; positivity
    have hR : 0 < Real.rpow L (4 + η) :=
      Real.rpow_pos_of_pos hL _
    have htarget : 0 ≤ C / (d * Real.rpow L (4 + η)) := by
      positivity
    change E ≤ C / (d * Real.rpow L (4 + η)) at hp
    have hmax :
        max 0 E ≤ C / (d * Real.rpow L (4 + η)) :=
      max_le htarget hp
    change d * max 0 E / L ^ 3 ≤
      C / (L ^ 3 * Real.rpow L (4 + η))
    have hL3 : 0 < L ^ 3 := pow_pos hL 3
    have hraw :
        d * max 0 E ≤ C / Real.rpow L (4 + η) := by
      have hm := mul_le_mul_of_nonneg_left hmax hd.le
      calc
        d * max 0 E
          ≤ d * (C / (d * Real.rpow L (4 + η))) := hm
        _ = C / Real.rpow L (4 + η) := by
          field_simp [hd.ne', hR.ne']
          ring
    calc
      d * max 0 E / L ^ 3
        ≤ (C / Real.rpow L (4 + η)) / L ^ 3 :=
          div_le_div_of_nonneg_right hraw hL3.le
      _ = C / (L ^ 3 * Real.rpow L (4 + η)) := by
        field_simp [hL3.ne', hR.ne']
        ring

/-- Existential seven-log Banks normal form equals the flexible pair-sum law. -/
theorem banksPairSumPoissonLogSaving_iff_flexiblePairSum :
    CriticalBanksWA07PairSumPoissonLogSaving ↔
      CriticalHighShellCenteredPairSumFlexibleLaw := by
  constructor
  · rintro ⟨η, hη⟩
    exact ⟨η, (banksPairSumPoissonLawAt_iff_flexiblePairSumAt η).mp hη⟩
  · rintro ⟨η, hη⟩
    exact ⟨η, (banksPairSumPoissonLawAt_iff_flexiblePairSumAt η).mpr hη⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
