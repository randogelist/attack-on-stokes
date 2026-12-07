import AttackOnCollatz.AHVRSupportFrontierAGeneratedDefect27
import Dagger.DensityTransfer

set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnCollatz

/-!
# Harmonic density of generated-check failures

A failure at cutoff `X₀` persists at every larger cutoff.  Its cutoff support
therefore contains the full tail `[X₀, ∞)`, has positive lower natural density,
and by the existing Dagger/Mazur transfer theorem has eventual positive
normalized harmonic mass.  Cofinal harmonic smallness consequently forces no
failure at any cutoff.
-/

/-- Failure support of the generated finite checker. -/
def GeneratedPrimeBatchFailure27 (X : ℕ) : Prop :=
  generatedPrimeBatchDefect27 X = 1

/-- Cofinal zero lower normalized harmonic density of generated-check failures. -/
def CofinalGeneratedPrimeFailureHarmonicSmall27 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
    DaggerMazur.density GeneratedPrimeBatchFailure27 (N + 1) < ε

/-- One failed cutoff forces failure at every larger cutoff. -/
theorem generatedPrimeBatchFailure27_of_le
    {X₀ X : ℕ} (hX₀ : GeneratedPrimeBatchFailure27 X₀)
    (hX : X₀ ≤ X) : GeneratedPrimeBatchFailure27 X := by
  unfold GeneratedPrimeBatchFailure27 at hX₀ ⊢
  have hle := generatedPrimeBatchDefect27_mono hX
  rw [hX₀] at hle
  rcases generatedPrimeBatchDefect27_eq_zero_or_one X with hZero | hOne
  · rw [hZero] at hle
    omega
  · exact hOne

/-- A single failed cutoff gives positive lower natural density of the complete
failure support. -/
theorem generatedPrimeBatchFailure27_posLowerDensity_of_failure
    {X₀ : ℕ} (hX₀ : GeneratedPrimeBatchFailure27 X₀) :
    DaggerMazur.PosLowerDensity GeneratedPrimeBatchFailure27 := by
  classical
  refine ⟨(1 / 2 : ℝ), by norm_num, 2 * X₀, ?_⟩
  intro N hN
  have hX₀N : X₀ ≤ N := by omega
  have hsubset :
      Finset.Ico X₀ N ⊆
        (Finset.range N).filter GeneratedPrimeBatchFailure27 := by
    intro n hn
    have hnIco := Finset.mem_Ico.mp hn
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr hnIco.2,
      generatedPrimeBatchFailure27_of_le hX₀ hnIco.1⟩
  have hcard := Finset.card_le_card hsubset
  have hcardIco : (Finset.Ico X₀ N).card = N - X₀ := by simp
  rw [hcardIco] at hcard
  have hcardR :
      ((N - X₀ : ℕ) : ℝ) ≤
        (((Finset.range N).filter GeneratedPrimeBatchFailure27).card : ℝ) := by
    exact_mod_cast hcard
  have hCastSub : ((N - X₀ : ℕ) : ℝ) = (N : ℝ) - (X₀ : ℝ) := by
    rw [Nat.cast_sub hX₀N]
  have hNReal : 2 * (X₀ : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hN
  rw [hCastSub] at hcardR
  norm_num at hcardR ⊢
  linarith

/-- If every cutoff succeeds, the failure harmonic mass vanishes identically. -/
theorem cofinalGeneratedPrimeFailureHarmonicSmall27_of_allZero
    (hAll : ∀ X : ℕ, generatedPrimeBatchDefect27 X = 0) :
    CofinalGeneratedPrimeFailureHarmonicSmall27 := by
  have hempty :
      GeneratedPrimeBatchFailure27 = (fun _ : ℕ => False) := by
    funext X
    apply propext
    simp [GeneratedPrimeBatchFailure27, hAll X]
  intro ε hε N₀
  refine ⟨N₀, le_rfl, ?_⟩
  rw [hempty, DaggerMazur.density_false]
  exact hε

/-- Cofinal harmonic smallness excludes every generated-check failure. -/
theorem allZero_generatedPrimeBatchDefect27_of_harmonicSmall
    (hSmall : CofinalGeneratedPrimeFailureHarmonicSmall27) :
    ∀ X : ℕ, generatedPrimeBatchDefect27 X = 0 := by
  intro X
  rcases generatedPrimeBatchDefect27_eq_zero_or_one X with hZero | hOne
  · exact hZero
  · exfalso
    have hDensity :
        DaggerMazur.PosLowerDensity GeneratedPrimeBatchFailure27 :=
      generatedPrimeBatchFailure27_posLowerDensity_of_failure hOne
    rcases DaggerMazur.positive_harmonic_lower hDensity with
      ⟨ε, hε, hEvent⟩
    rcases eventually_atTop.1 hEvent with ⟨N₀, hN₀⟩
    rcases hSmall ε hε N₀ with ⟨N, hN, hSmallN⟩
    have hLarge := hN₀ (N + 1) (by omega)
    exact (not_lt_of_ge hLarge) hSmallN

/-- Harmonic smallness is exactly cofinal zero cutoff defect. -/
theorem GENERATED_PRIME_FAILURE_HARMONIC_SMALL_IFF_COFINAL_ZERO_DEFECT_27 :
    CofinalGeneratedPrimeFailureHarmonicSmall27 ↔
      CofinalZeroGeneratedPrimeBatchDefect27 := by
  constructor
  · intro hSmall
    exact cofinalZeroGeneratedPrimeBatchDefect27_of_allZero
      (allZero_generatedPrimeBatchDefect27_of_harmonicSmall hSmall)
  · intro hZero
    exact cofinalGeneratedPrimeFailureHarmonicSmall27_of_allZero
      (all_zero_generatedPrimeBatchDefect27_of_cofinalZero hZero)

/-- Prime-start Collatz is exactly zero lower normalized harmonic density of the
generated-check failure support. -/
theorem FRONTIER_A_PRIME_SUPPORT_IFF_GENERATED_FAILURE_HARMONIC_SMALL_27 :
    FrontierAPrimeSupportCollatz27 ↔
      CofinalGeneratedPrimeFailureHarmonicSmall27 :=
  FRONTIER_A_PRIME_SUPPORT_IFF_COFINAL_ZERO_GENERATED_DEFECT_27.trans
    GENERATED_PRIME_FAILURE_HARMONIC_SMALL_IFF_COFINAL_ZERO_DEFECT_27.symm

/-- Under the explicit AHVRPNT/Mazur inputs, full published Collatz is exactly
zero lower normalized harmonic density of generated-check failures. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_GENERATED_FAILURE_HARMONIC_SMALL_27
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔
      CofinalGeneratedPrimeFailureHarmonicSmall27 :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_COFINAL_ZERO_GENERATED_DEFECT_27
    hMazur hVariance).trans
      GENERATED_PRIME_FAILURE_HARMONIC_SMALL_IFF_COFINAL_ZERO_DEFECT_27.symm

end AttackOnCollatz
