import MasterPackage.AffinePowerRateWindows_uncompiled
import MasterPackage.WeilTwoPointGramV36_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.WeilQuantitativeWindowEdges_uncompiled

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineSingularSeriesConvergenceV34
open AffineFiniteWindowError_uncompiled
open AffinePowerRateWindows_uncompiled
open RelativePrimePatternGaps_uncompiled
open LiteralPairGramV35
open WeilTwoPointGramV36
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver

/-! UNCOMPILED. Transfer a genuine quantitative error on the spectral
Weil Gram entry to an actual prime-pair window. Fixed-cutoff ordered
convergence alone supplies no such rate. The Weil formula and
principal-strip RH are still explicit inputs. -/

/-- The unnormalized error is exactly the correlation prefix error. -/
theorem WEIL_UNNORMALIZED_ERROR_EQ_AFFINE_PREFIX_ERROR
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (d X : ℕ) (hd : 0 < d) (hX : 0 < X) :
    |(X : ℝ) * (spectralWeilGram X 0 d - pairSingularConstant d)| =
      affinePrefixError (pairPattern d).toAffineSystem
        (pairSingularConstant d) X := by
  have hx : (X : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hX)
  rw [WEIL_GRAM_EQ_MANGOLDT_GRAM hW hRH,
    pairGramEntry_zero_eq]
  unfold affinePrefixError
  change |(X : ℝ) * (pairWeightedMass d X / (X : ℝ) -
        pairSingularConstant d)| =
    |(pairPattern d).weightedCorrelation X - pairSingularConstant d * (X : ℝ)|
  rw [pair_weightedCorrelation_eq d X hd]
  congr 1
  field_simp [hx] <;> ring

def WeilPairPowerRate (d : ℕ) (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
    |(X : ℝ) * (spectralWeilGram X 0 d - pairSingularConstant d)| ≤
      C * (X : ℝ) ^ θ

theorem WEIL_POWER_RATE_IFF_AFFINE_POWER_RATE
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (d : ℕ) (hd : 0 < d) (θ : ℝ) :
    WeilPairPowerRate d θ ↔
      AffinePrefixPowerRate (pairPattern d).toAffineSystem
        (pairSingularConstant d) θ := by
  constructor
  · rintro ⟨C, hC, K, hK⟩
    refine ⟨C, hC, max K 1, ?_⟩
    intro X hX
    have hx : 0 < X := (le_max_right K 1).trans hX
    rw [← WEIL_UNNORMALIZED_ERROR_EQ_AFFINE_PREFIX_ERROR hW hRH d X hd hx]
    exact hK X ((le_max_left K 1).trans hX)
  · rintro ⟨C, hC, K, hK⟩
    refine ⟨C, hC, max K 1, ?_⟩
    intro X hX
    have hx : 0 < X := (le_max_right K 1).trans hX
    rw [WEIL_UNNORMALIZED_ERROR_EQ_AFFINE_PREFIX_ERROR hW hRH d X hd hx]
    exact hK X ((le_max_left K 1).trans hX)

theorem WEIL_PAIR_POWER_RATE_TO_SHRINKING_WINDOWS
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (d : ℕ) (hd : 0 < d) (he : 2 ∣ d) (θ : ℝ)
    (hθ : (1 / 2 : ℝ) < θ) (hRate : WeilPairPowerRate d θ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ K : ℕ, ∀ X Y : ℕ,
      K ≤ X → X < Y → Y ≤ 2 * X →
      D * (X : ℝ) ^ θ < (Y : ℝ) - (X : ℝ) →
      ∃ n : ℕ, X < n ∧ n ≤ Y ∧ n.Prime ∧ (n + d).Prime := by
  let S := (pairPattern d).toAffineSystem
  have hS : S.Eligible := pair_eligible_even d he
  have hσ : 0 < pairSingularConstant d :=
    (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S hS).2
  have hA := (WEIL_POWER_RATE_IFF_AFFINE_POWER_RATE hW hRH d hd θ).mp hRate
  obtain ⟨D, hD, K, hK⟩ :=
    AFFINE_POWER_RATE_TO_WINDOW_HIT S hS.2.1
      (pairSingularConstant d) θ hσ hθ hA
  refine ⟨D, hD, K, ?_⟩
  intro X Y hX hXY hY hWidth
  obtain ⟨n, hn, hnY, hp⟩ := hK X Y hX hXY hY hWidth
  exact ⟨n, hn, hnY, (pair_primePattern_iff d n).mp hp⟩

theorem WEIL_TWIN_POWER_RATE_TO_NEXT_HIT_BOUND
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (θ : ℝ) (hθ : (1 / 2 : ℝ) < θ)
    (hRate : WeilPairPowerRate 2 θ)
    (hC : CofinalHits (pairPrimeAt 2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ K : ℕ, ∀ X H : ℕ,
      K ≤ X → 0 < H → H ≤ X →
      D * (X : ℝ) ^ θ < (H : ℝ) →
      nextHit (pairPrimeAt 2) hC X ≤ X + H := by
  obtain ⟨D, hD, K, hK⟩ :=
    WEIL_PAIR_POWER_RATE_TO_SHRINKING_WINDOWS hW hRH 2
      (by decide) (by decide) θ hθ hRate
  refine ⟨D, hD, K, ?_⟩
  intro X H hX hH hHX hWidth
  have hw : D * (X : ℝ) ^ θ < ((X + H : ℕ) : ℝ) - (X : ℝ) := by
    push_cast
    linarith
  obtain ⟨n, hn, hnY, hp, hq⟩ := hK X (X + H) hX (by omega) (by omega) hw
  exact (nextHit_le (pairPrimeAt 2) hC X n hn ⟨hp, hq⟩).trans hnY

end MasterPackage.WeilQuantitativeWindowEdges_uncompiled
