import MasterPackage.WeilUniformCertificateHeightV41_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.WeilNumericalEnclosureV41

open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver
open WeilCertifiedTailV40
open WeilQuantitativeHeightV41
open WeilUniformCertificateHeightV41

/-!
# V41: numerical error receiving interface

The exact-real middle readout is not a certified floating-point computation.
This module accepts an arbitrary approximation only with an explicit
uniform absolute error certificate at the actual selected spectral height.
The approximation itself can be replaced without changing the arithmetic
criterion.

The window tail error is a common bound for every n in [2,X+2].
If the certified numerical error and the common tail error together
are strictly less than 1/4, the lower threshold classifies every integer
in that window exactly, under the named classical hypotheses.

This does not construct an error-certified zero list, evaluate the
archimedean correction, or assert cofinal twin positivity.
Prepared uncompiled source.
-/

/-- Actual numerical readout enclosure at the chosen height. -/
def WindowNumericalError (X : ℕ) (u : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ X+2 →
    |u n-middleReadout (commonHeight X) n| ≤ ε

/-- Conservative lower endpoint using one common error over the window. -/
def numericalLowerRatio
    (C : ℝ) (X : ℕ) (u : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  u n-ε-windowTailError C X

def NumericalPrimeAt
    (C : ℝ) (X : ℕ) (u : ℕ → ℝ) (ε : ℝ) (n : ℕ) : Prop :=
  2 ≤ n ∧ n ≤ X+2 ∧ (1/2 : ℝ) < numericalLowerRatio C X u ε n

/-- Error relative to the actual normalized Mangoldt ratio, rather
    than an unidentified spectral target. -/
theorem NUMERICAL_READOUT_TOTAL_ERROR
    (hS : ZeroKernelSummable) (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (C : ℝ) (hCount : ExplicitZeroCountBound C)
    (X : ℕ) (u : ℕ → ℝ) (ε : ℝ) (hNum : WindowNumericalError X u ε)
    (n : ℕ) (hn : 2 ≤ n) (hnX : n ≤ X+2) :
    |u n-AttackOnTPC.QuarterGap.ratio n| ≤ ε+windowTailError C X := by
  have hTail := WEIL_MIDDLE_READOUT_TAIL_BOUND hS (commonHeight X) n hn
  have hScale := mul_le_mul_of_nonneg_left
    (LOGARITHMIC_TAIL_BUDGET_SOUND hS C hCount (commonHeight X))
    (ratioTailFactor_nonneg n hn)
  have hWindow := UNIFORM_WINDOW_RATIO_ERROR hS C hCount X n hn hnX
  have hMid : |middleReadout (commonHeight X) n-weilReadout n| ≤
      windowTailError C X :=
    hTail.trans (hScale.trans hWindow)
  rw [WEIL_EXACT_RATIO_READOUT hW hRH n hn] at hMid
  calc
    _ = |(u n-middleReadout (commonHeight X) n) +
        (middleReadout (commonHeight X) n-AttackOnTPC.QuarterGap.ratio n)| := by
      congr 1
      ring
    _ ≤ |u n-middleReadout (commonHeight X) n| +
        |middleReadout (commonHeight X) n-AttackOnTPC.QuarterGap.ratio n| :=
      abs_add_le _ _
    _ ≤ _ := add_le_add (hNum n hn hnX) hMid

/-- Every accepted finite numerical certificate is sound. -/
theorem NUMERICAL_PRIME_SOUND
    (hS : ZeroKernelSummable) (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (C : ℝ) (hCount : ExplicitZeroCountBound C)
    (X : ℕ) (u : ℕ → ℝ) (ε : ℝ) (hNum : WindowNumericalError X u ε)
    (n : ℕ) (h : NumericalPrimeAt C X u ε n) :
    n.Prime := by
  have he := NUMERICAL_READOUT_TOTAL_ERROR hS hW hRH C hCount X u ε
    hNum n h.1 h.2.1
  have hlo := (le_abs_self (u n-AttackOnTPC.QuarterGap.ratio n)).trans he
  apply (AttackOnTPC.QuarterGap.prime_iff_half_lt_ratio h.1).mpr
  have hpos := h.2.2
  unfold numericalLowerRatio at hpos
  linarith only [hlo,hpos]

/-- Every true prime in the window is accepted with a strict quarter-gap budget. -/
theorem NUMERICAL_PRIME_COMPLETE
    (hS : ZeroKernelSummable) (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (C : ℝ) (hCount : ExplicitZeroCountBound C)
    (X : ℕ) (u : ℕ → ℝ) (ε : ℝ) (hNum : WindowNumericalError X u ε)
    (hSmall : ε+windowTailError C X < 1/4)
    (n : ℕ) (hp : n.Prime) (hnX : n ≤ X+2) :
    NumericalPrimeAt C X u ε n := by
  have he := NUMERICAL_READOUT_TOTAL_ERROR hS hW hRH C hCount X u ε
    hNum n hp.two_le hnX
  have hlo := (neg_le_abs (u n-AttackOnTPC.QuarterGap.ratio n)).trans he
  rw [AttackOnTPC.QuarterGap.ratio_eq_one_of_prime hp] at hlo
  refine ⟨hp.two_le,hnX,?_⟩
  unfold numericalLowerRatio
  linarith only [hlo,hSmall]

/-- Fixed numerical accuracy 1/16 suffices at all sufficiently large
    quadratic heights, PROVIDED the accuracy certificate is supplied. -/
theorem QUADRATIC_HEIGHT_NUMERICAL_WINDOW_EXACT
    (hS : ZeroKernelSummable) (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (C : ℝ) (hC : 0 ≤ C) (hCount : ExplicitZeroCountBound C) :
    ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
      ∀ u : ℕ → ℝ, WindowNumericalError X u (1/16) →
        ∀ n : ℕ, 2 ≤ n → n ≤ X+2 →
          (NumericalPrimeAt C X u (1/16) n ↔ n.Prime) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((tendsto_order.1 (QUADRATIC_HEIGHT_UNIFORM_ERROR_TENDS_ZERO C hC)).2
      (1/8) (by norm_num))
  refine ⟨K,?_⟩
  intro X hX u hNum n hn hnX
  constructor
  · exact NUMERICAL_PRIME_SOUND hS hW hRH C hCount X u _ hNum n
  · intro hp
    apply NUMERICAL_PRIME_COMPLETE hS hW hRH C hCount X u _ hNum _ n hp hnX
    linarith only [hK X hX]

/-- A supplied family of certified numerical readouts allows an exact
    TPC-strength frontier with neither a free height nor a free tolerance. -/
def CofinalNumericalTwins (C : ℝ) (u : ℕ → ℕ → ℝ) : Prop :=
  ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧
    NumericalPrimeAt C n (u n) (1/16) n ∧
    NumericalPrimeAt C n (u n) (1/16) (n+2)

theorem TPC_IFF_COFINAL_NUMERICAL_TWINS
    (hS : ZeroKernelSummable) (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (C : ℝ) (hC : 0 ≤ C) (hCount : ExplicitZeroCountBound C)
    (u : ℕ → ℕ → ℝ)
    (hNum : ∀ X : ℕ, WindowNumericalError X (u X) (1/16)) :
    AttackOnTPC.TwinPrimeConjecture ↔ CofinalNumericalTwins C u := by
  constructor
  · intro ht R
    obtain ⟨K,hK⟩ := QUADRATIC_HEIGHT_NUMERICAL_WINDOW_EXACT
      hS hW hRH C hC hCount
    obtain ⟨n,hn,hp⟩ := ht (max R K)
    have hKn := (le_max_right R K).trans hn
    exact ⟨n,(le_max_left R K).trans hn,
      (hK n hKn (u n) (hNum n) n hp.1.two_le (by omega)).mpr hp.1,
      (hK n hKn (u n) (hNum n) (n+2) hp.2.two_le le_rfl).mpr hp.2⟩
  · intro ht R
    obtain ⟨n,hn,h₁,h₂⟩ := ht R
    exact ⟨n,hn,
      NUMERICAL_PRIME_SOUND hS hW hRH C hCount n (u n) _ (hNum n) n h₁,
      NUMERICAL_PRIME_SOUND hS hW hRH C hCount n (u n) _ (hNum n) (n+2) h₂⟩

end MasterPackage.WeilNumericalEnclosureV41

#print axioms MasterPackage.WeilNumericalEnclosureV41.NUMERICAL_READOUT_TOTAL_ERROR
#print axioms MasterPackage.WeilNumericalEnclosureV41.NUMERICAL_PRIME_SOUND
#print axioms MasterPackage.WeilNumericalEnclosureV41.NUMERICAL_PRIME_COMPLETE
#print axioms MasterPackage.WeilNumericalEnclosureV41.QUADRATIC_HEIGHT_NUMERICAL_WINDOW_EXACT
#print axioms MasterPackage.WeilNumericalEnclosureV41.TPC_IFF_COFINAL_NUMERICAL_TWINS
