import MasterPackage.AffineLocalPowerAbsorption_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.WeilLocalPowerGapEdges_uncompiled

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineSingularSeriesConvergenceV34
open AffineLocalPowerAbsorption_uncompiled
open RelativePrimePatternGaps_uncompiled
open RoundedPowerGapEdges_uncompiled
open WeilQuantitativeWindowEdges_uncompiled
open LiteralPairGramV35
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver

/-! UNCOMPILED. A fixed positive even gap with a supplied spectral
power-rate estimate now has a least-gap receiver at any exponent
0 < theta < 1. The previous prefix stripping restriction theta > 1/2
is removed by the local proper-power count. No spectral estimate or RH
claim is made. -/

theorem WEIL_PAIR_POWER_RATE_TO_LOCAL_WINDOWS
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (d : ℕ) (hd : 0 < d) (he : 2 ∣ d)
    (θ : ℝ) (hθ : 0 < θ) (hRate : WeilPairPowerRate d θ) :
    PowerWindowHits (pairPrimeAt d) θ := by
  let S := (pairPattern d).toAffineSystem
  have hS : S.Eligible := pair_eligible_even d he
  have hσ : 0 < pairSingularConstant d :=
    (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S hS).2
  have hA := (WEIL_POWER_RATE_IFF_AFFINE_POWER_RATE hW hRH d hd θ).mp hRate
  obtain ⟨D, hD, K, hK⟩ :=
    AFFINE_POWER_RATE_TO_LOCAL_WINDOW_HIT S hS.2.1
      (pairSingularConstant d) θ hσ hθ hA
  refine ⟨D, hD, K, ?_⟩
  intro X Y hX hXY hY hWidth
  obtain ⟨n, hn, hnY, hp⟩ := hK X Y hX hXY hY hWidth
  exact ⟨n, hn, hnY, (pair_primePattern_iff d n).mp hp⟩

theorem WEIL_PAIR_POWER_RATE_TO_LOCAL_LEAST_GAP
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (d : ℕ) (hd : 0 < d) (he : 2 ∣ d)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (hRate : WeilPairPowerRate d θ) :
    ∃ hC : CofinalHits (pairPrimeAt d), ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ X : ℕ, K ≤ X →
        (nextHit (pairPrimeAt d) hC X : ℝ) - (X : ℝ) ≤ C * (X : ℝ) ^ θ :=
  POWER_WINDOW_HITS_TO_LEAST_GAP_BOUND (pairPrimeAt d) θ hθ.le hθ1
    (WEIL_PAIR_POWER_RATE_TO_LOCAL_WINDOWS hW hRH d hd he θ hθ hRate)

theorem WEIL_TWIN_POWER_RATE_TO_LOCAL_LEAST_GAP
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (hRate : WeilPairPowerRate 2 θ) :
    ∃ hC : CofinalHits (pairPrimeAt 2), ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ X : ℕ, K ≤ X →
        (nextHit (pairPrimeAt 2) hC X : ℝ) - (X : ℝ) ≤ C * (X : ℝ) ^ θ :=
  WEIL_PAIR_POWER_RATE_TO_LOCAL_LEAST_GAP hW hRH 2
    (by decide) (by decide) θ hθ hθ1 hRate

end MasterPackage.WeilLocalPowerGapEdges_uncompiled
