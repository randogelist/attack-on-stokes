import AttackOnTPC
import AttackOnTPC.PrimeQuarterGap

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped Topology CompactlySupported BigOperators
open LanglandsAssembly.AHVRPNTSharpCutoff

namespace AttackOnTPC.QuarterGap

/-- Readout from the actual AHVRPNT critical zero statistic. -/
def spectralRatio (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (X n : ℕ) : ℝ :=
  spectralReadout χ D X n / Real.log (n : ℝ)

/-- Signed moving-test discrepancy. Positive values are overestimation
of the true normalized von Mangoldt coefficient. -/
def relativeDefect (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (X n : ℕ) : ℝ :=
  Real.pi * (primeStatistic χ X (D.test X n) -
    zeroStatistic χ (D.test X n)) / Real.log (n : ℝ)

theorem spectralRatio_sub_defect (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (hD : FiniteDualInversion χ D)
    {X n : ℕ} (hn : 2 ≤ n) (hnX : n ≤ X) :
    spectralRatio χ D X n - relativeDefect χ D X n = ratio n := by
  have h := READOUT_ERROR_IDENTITY χ D X n
  rw [hD X n hn hnX] at h
  have he : spectralReadout χ D X n -
      Real.pi * (primeStatistic χ X (D.test X n) -
        zeroStatistic χ (D.test X n)) =
      ArithmeticFunction.vonMangoldt n := by linarith
  unfold spectralRatio relativeDefect ratio
  rw [← sub_div, he]

def coordinateScore (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (X n : ℕ) : ℝ :=
  score (spectralRatio χ D X n) (relativeDefect χ D X n)

theorem coordinateScore_pos_iff (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (hD : FiniteDualInversion χ D)
    {X n : ℕ} (hn : 2 ≤ n) (hnX : n ≤ X) :
    0 < coordinateScore χ D X n ↔
      n.Prime ∧ |relativeDefect χ D X n| < 1 / 4 :=
  score_pos_iff hn _ _ (spectralRatio_sub_defect χ D hD hn hnX)

/-- One real margin per shifted pair; no proper-power subtraction and
no prime indicator in the certificate. -/
def pairScore (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (X n : ℕ) : ℝ :=
  min (coordinateScore χ D X n) (coordinateScore χ D X (n + 2))

def CofinalQuarterGap (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) : Prop :=
  ∀ R : ℕ, ∃ X n : ℕ, max R 2 ≤ n ∧ n + 2 ≤ X ∧
    0 < pairScore χ D X n

theorem TPC_OF_COFINAL_QUARTER_GAP (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (hD : FiniteDualInversion χ D)
    (h : CofinalQuarterGap χ D) : TwinPrimeConjecture := by
  intro R
  obtain ⟨X, n, hn, hX, hpos⟩ := h R
  have hn2 : 2 ≤ n := (le_max_right R 2).trans hn
  have hs : 0 < coordinateScore χ D X n ∧
      0 < coordinateScore χ D X (n + 2) := by
    simpa only [pairScore, lt_min_iff] using hpos
  have hp := (coordinateScore_pos_iff χ D hD hn2
    (show n ≤ X by omega)).mp hs.1
  have hq := (coordinateScore_pos_iff χ D hD
    (show 2 ≤ n + 2 by omega) hX).mp hs.2
  exact ⟨n, (le_max_left R 2).trans hn, hp.1, hq.1⟩

/-- A stronger cofinal accuracy property is not implied by fixed-test
convergence. Even if supplied, it does not prove that the spectral pair
score is cofinally positive. -/
def CofinalUniformQuarterAccuracy (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) : Prop :=
  ∀ R : ℕ, ∃ X : ℕ, R ≤ X ∧
    ∀ n : ℕ, 2 ≤ n → n ≤ X → |relativeDefect χ D X n| < 1 / 4

theorem TPC_IFF_COFINAL_QUARTER_GAP_OF_ACCURACY
    (χ : DirichletCharacter ℂ 1) (D : MovingTests)
    (hD : FiniteDualInversion χ D)
    (hacc : CofinalUniformQuarterAccuracy χ D) :
    TwinPrimeConjecture ↔ CofinalQuarterGap χ D := by
  constructor
  · intro h R
    obtain ⟨n, hn, hp, hq⟩ := h (max R 2)
    obtain ⟨X, hX, hbound⟩ := hacc (n + 2)
    have hn2 : 2 ≤ n := (le_max_right R 2).trans hn
    have hnp : n ≤ X := by omega
    have hnq : 2 ≤ n + 2 := by omega
    have hs := (coordinateScore_pos_iff χ D hD hn2 hnp).mpr
      ⟨hp, hbound n hn2 hnp⟩
    have ht := (coordinateScore_pos_iff χ D hD hnq hX).mpr
      ⟨hq, hbound (n + 2) hnq hX⟩
    exact ⟨X, n, hn, hX, by simpa only [pairScore, lt_min_iff] using And.intro hs ht⟩
  · exact TPC_OF_COFINAL_QUARTER_GAP χ D hD

/-- The exact outstanding spectral correlation provider. -/
def QuarterGapProvider (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) : Prop :=
  SharpReconstruction χ → CofinalQuarterGap χ D

/-- The receiving theorem is conditional on actual AHVRPNT and the new
cofinal gap provider. It uses the previously prepared finite dual proof. -/
theorem AHVRPNT_GP_GGH_TPC_QUARTER_FRONTIER
    (χ : DirichletCharacter ℂ 1) (hχ : χ.IsPrimitive)
    (hAHVR : AHVRPNT_UNCONDITIONAL)
    (hGap : QuarterGapProvider χ logarithmicDualTests) :
    GPTailFloor ∧ GGHTailSaturation ∧ TwinPrimeConjecture := by
  have h := TPC_OF_COFINAL_QUARTER_GAP χ logarithmicDualTests
    (LOGARITHMIC_FINITE_DUAL_INVERSION χ) (hGap (hAHVR 1 χ hχ))
  exact ⟨TPC_IFF_GP_TAIL_FLOOR.mp h, TPC_IFF_GGH_TAIL_SATURATION.mp h, h⟩

end AttackOnTPC.QuarterGap
