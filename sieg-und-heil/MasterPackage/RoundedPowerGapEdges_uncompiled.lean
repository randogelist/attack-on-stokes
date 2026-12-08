import MasterPackage.WeilQuantitativeWindowEdges_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.RoundedPowerGapEdges_uncompiled

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffinePowerRateWindows_uncompiled
open RelativePrimePatternGaps_uncompiled
open WeilQuantitativeWindowEdges_uncompiled
open LiteralPairGramV35
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver

/-! UNCOMPILED. The previous window receiver required an independently
supplied integer width. Construct that width from the real power budget.
The next-hit bound is then a literal eventually valid power inequality,
including existence of the cofinal-hit witness. No rate is asserted. -/

def roundedPowerWidth (D θ : ℝ) (X : ℕ) : ℕ :=
  Nat.floor (D * (X : ℝ) ^ θ) + 1

theorem roundedPowerWidth_bounds (D θ : ℝ) (hD : 0 ≤ D)
    (hθ : 0 ≤ θ) (X : ℕ) (hX : 1 ≤ X) :
    0 < roundedPowerWidth D θ X ∧
      D * (X : ℝ) ^ θ < (roundedPowerWidth D θ X : ℝ) ∧
      (roundedPowerWidth D θ X : ℝ) ≤ (D + 1) * (X : ℝ) ^ θ := by
  have hx1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hp : 1 ≤ (X : ℝ) ^ θ := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hx1 hθ
  have hnn : 0 ≤ D * (X : ℝ) ^ θ :=
    mul_nonneg hD (Real.rpow_nonneg (by positivity) _)
  have hlo := Nat.lt_floor_add_one (D * (X : ℝ) ^ θ)
  have hhi := Nat.floor_le hnn
  refine ⟨by unfold roundedPowerWidth; omega, ?_, ?_⟩
  · simpa only [roundedPowerWidth, Nat.cast_add, Nat.cast_one] using hlo
  · unfold roundedPowerWidth
    push_cast
    calc
      _ ≤ D * (X : ℝ) ^ θ + 1 := add_le_add_right hhi 1
      _ ≤ (D + 1) * (X : ℝ) ^ θ := by nlinarith only [hp]

theorem eventually_scaled_power_le_self (D θ : ℝ) (hθ : θ < 1) :
    ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
      (D + 1) * (X : ℝ) ^ θ ≤ (X : ℝ) := by
  have hNat : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge b
    exact eventually_atTop.2 ⟨N, fun X hX =>
      hN.trans (by exact_mod_cast hX)⟩
  have hGrow : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - θ)) atTop atTop :=
    (Real.tendsto_rpow_atTop (show 0 < 1 - θ by linarith)).comp hNat
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((tendsto_atTop.1 hGrow) (D + 1))
  refine ⟨max K 1, ?_⟩
  intro X hX
  have hx : 0 < (X : ℝ) := by
    exact_mod_cast (show 0 < X from lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_right K 1).trans hX))
  calc
    _ ≤ (X : ℝ) ^ (1 - θ) * (X : ℝ) ^ θ :=
      mul_le_mul_of_nonneg_right (hK X ((le_max_left K 1).trans hX))
        (Real.rpow_nonneg hx.le _)
    _ = (X : ℝ) := by
      rw [← Real.rpow_add hx, show 1 - θ + θ = 1 by ring, Real.rpow_one]

/-- A window guarantee with a sublinear power threshold. -/
def PowerWindowHits (p : ℕ → Prop) (θ : ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∃ K : ℕ, ∀ X Y : ℕ,
    K ≤ X → X < Y → Y ≤ 2 * X →
    D * (X : ℝ) ^ θ < (Y : ℝ) - (X : ℝ) →
    ∃ n : ℕ, X < n ∧ n ≤ Y ∧ p n

theorem POWER_WINDOW_HITS_TO_ROUNDED_HIT
    (p : ℕ → Prop) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (h : PowerWindowHits p θ) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
      ∃ n : ℕ, X < n ∧ p n ∧ (n : ℝ) - (X : ℝ) ≤ C * (X : ℝ) ^ θ := by
  obtain ⟨D, hD, K, hK⟩ := h
  obtain ⟨J, hJ⟩ := eventually_scaled_power_le_self D θ hθ1
  refine ⟨D + 1, by linarith, max K (max J 1), ?_⟩
  intro X hX
  have hKX := (le_max_left K (max J 1)).trans hX
  have hJX := (le_max_left J 1).trans ((le_max_right K (max J 1)).trans hX)
  have h1X : 1 ≤ X := (le_max_right J 1).trans ((le_max_right K (max J 1)).trans hX)
  let H := roundedPowerWidth D θ X
  obtain ⟨hH, hLo, hHi⟩ := roundedPowerWidth_bounds D θ hD hθ0 X h1X
  have hHX : H ≤ X := by
    exact_mod_cast (hHi.trans (hJ X hJX))
  have hWidth : D * (X : ℝ) ^ θ < ((X + H : ℕ) : ℝ) - (X : ℝ) := by
    push_cast
    change D * (X : ℝ) ^ θ < (X : ℝ) + (H : ℝ) - (X : ℝ)
    have hLo' : D * (X : ℝ) ^ θ < (H : ℝ) := hLo
    linarith only [hLo']
  have hH' : 0 < H := hH
  obtain ⟨n, hn, hnY, hp⟩ :=
    hK X (X + H) hKX (by omega) (by omega) hWidth
  have hnY' : (n : ℝ) ≤ (X : ℝ) + (H : ℝ) := by exact_mod_cast hnY
  have hHi' : (H : ℝ) ≤ (D + 1) * (X : ℝ) ^ θ := hHi
  exact ⟨n, hn, hp, by linarith only [hnY', hHi']⟩

/-- The gap estimate now includes cofinal existence, rather than assuming
it merely to define the least next hit. -/
theorem POWER_WINDOW_HITS_TO_LEAST_GAP_BOUND
    (p : ℕ → Prop) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (h : PowerWindowHits p θ) :
    ∃ hC : CofinalHits p, ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ X : ℕ, K ≤ X →
        (nextHit p hC X : ℝ) - (X : ℝ) ≤ C * (X : ℝ) ^ θ := by
  obtain ⟨C, hCpos, K, hK⟩ := POWER_WINDOW_HITS_TO_ROUNDED_HIT p θ hθ0 hθ1 h
  have hC : CofinalHits p := by
    intro R
    obtain ⟨n, hn, hp, _hBound⟩ := hK (max K R) (le_max_left K R)
    exact ⟨n, (le_max_right K R).trans hn.le, hp⟩
  refine ⟨hC, C, hCpos, K, ?_⟩
  intro X hX
  obtain ⟨n, hn, hp, hBound⟩ := hK X hX
  have hle : (nextHit p hC X : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (nextHit_le p hC X n hn hp)
  linarith only [hle, hBound]

theorem AFFINE_POWER_RATE_TO_LEAST_GAP_BOUND
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (σ θ : ℝ) (hσ : 0 < σ) (hθ0 : (1 / 2 : ℝ) < θ)
    (hθ1 : θ < 1) (hRate : AffinePrefixPowerRate S σ θ) :
    ∃ hC : CofinalHits S.PrimePatternAt, ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ X : ℕ, K ≤ X →
        (nextHit S.PrimePatternAt hC X : ℝ) - (X : ℝ) ≤ C * (X : ℝ) ^ θ :=
  POWER_WINDOW_HITS_TO_LEAST_GAP_BOUND S.PrimePatternAt θ
    (by linarith) hθ1
    (AFFINE_POWER_RATE_TO_WINDOW_HIT S hSlopes σ θ hσ hθ0 hRate)

theorem WEIL_PAIR_POWER_RATE_TO_LEAST_GAP_BOUND
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (d : ℕ) (hd : 0 < d) (he : 2 ∣ d)
    (θ : ℝ) (hθ0 : (1 / 2 : ℝ) < θ) (hθ1 : θ < 1)
    (hRate : WeilPairPowerRate d θ) :
    ∃ hC : CofinalHits (pairPrimeAt d), ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ X : ℕ, K ≤ X →
        (nextHit (pairPrimeAt d) hC X : ℝ) - (X : ℝ) ≤ C * (X : ℝ) ^ θ :=
  POWER_WINDOW_HITS_TO_LEAST_GAP_BOUND (pairPrimeAt d) θ
    (by linarith) hθ1
    (WEIL_PAIR_POWER_RATE_TO_SHRINKING_WINDOWS hW hRH d hd he θ hθ0 hRate)

theorem WEIL_TWIN_POWER_RATE_TO_LEAST_GAP_BOUND
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (θ : ℝ) (hθ0 : (1 / 2 : ℝ) < θ) (hθ1 : θ < 1)
    (hRate : WeilPairPowerRate 2 θ) :
    ∃ hC : CofinalHits (pairPrimeAt 2), ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ X : ℕ, K ≤ X →
        (nextHit (pairPrimeAt 2) hC X : ℝ) - (X : ℝ) ≤ C * (X : ℝ) ^ θ :=
  WEIL_PAIR_POWER_RATE_TO_LEAST_GAP_BOUND hW hRH 2
    (by decide) (by decide) θ hθ0 hθ1 hRate

end MasterPackage.RoundedPowerGapEdges_uncompiled
