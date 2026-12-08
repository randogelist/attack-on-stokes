import MasterPackage.LogarithmicWindowReceiver_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.AffineLocalLogMargin_uncompiled

open ChallengerDefinitions
open AffineTailSectorGPRib
open AffinePrimePowerStrippingV31
open AffinePrimePowerNativeBoundV32
open AffineFiniteWindowError_uncompiled
open AffineLocalPowerAbsorption_uncompiled
open LogarithmicWindowReceiver_uncompiled

/-! UNCOMPILED. Preserve the actual logarithmic term in local stripping,
instead of absorbing it into an arbitrarily small positive power.
A positive linear local margin at the logarithmic scale is sufficient
and is invariant under removal of proper prime powers. -/

/-- The loss has a fixed logarithmic additive term and an arbitrarily
small linear-in-width term, uniformly for X<Y<=2X after a cutoff. -/
theorem LOCAL_CONTAMINATION_LOG_ABSORPTION
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (η : ℝ) (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ K : ℕ, ∀ X Y : ℕ,
      K ≤ X → X < Y → Y ≤ 2 * X →
      affinePrimePowerContamination S (X + 1) Y ≤
        B * logGauge (localLogExponent S) X + η * ((Y : ℝ) - (X : ℝ)) := by
  let A : ℝ := (affineEnvelopeCoefficient S : ℝ)
  let C : ℝ := 2 * (S.forms.card : ℝ) / Real.log 2
  let m := localLogExponent S
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨J, hJ⟩ := scaled_log_power_le_power (A * C) m (1 / 2) (η / 2)
    (mul_nonneg hA hC) (by norm_num) (by positivity)
  refine ⟨2 * C, by positivity, max J (max 2 (3 * affineEnvelopeCoefficient S)), ?_⟩
  intro X Y hX hXY hY
  have hJX : J ≤ X := by omega
  have hX2 : 2 ≤ X := by omega
  have hXA : 3 * affineEnvelopeCoefficient S ≤ X := by omega
  let q := Nat.sqrt X
  have hq : 0 < q := Nat.sqrt_pos.mpr (by omega)
  have hqSq : q ^ 2 ≤ X + 1 := (Nat.sqrt_le' X).trans (Nat.le_succ X)
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  let H : ℝ := (Y : ℝ) - (X : ℝ)
  have hH : 0 ≤ H := sub_nonneg.mpr (by exact_mod_cast hXY.le)
  have hprod : localLogCoefficient S X * A ≤
      η / 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ = (A * C) * (2 * Real.log (X : ℝ)) ^ m := by
        dsimp [localLogCoefficient, C, m]
        ring
      _ ≤ _ := hJ X hJX
  have hRoot : (X : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (q : ℝ) :=
    sqrt_block_lower X (by omega)
  have hcoef : localLogCoefficient S X * A ≤ η * (q : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hRoot (show 0 ≤ η / 2 by positivity)
    linarith only [hprod, h]
  have hdiv : localLogCoefficient S X * A / (q : ℝ) ≤ η :=
    (div_le_iff₀ hqr).mpr hcoef
  have hbase : 2 * localLogCoefficient S X ≤
      2 * C * logGauge m X := by
    change 2 * (C * (2 * Real.log (X : ℝ)) ^ m) ≤
      2 * C * (1 + (2 * Real.log (X : ℝ)) ^ m)
    nlinarith only [hC]
  calc
    _ ≤ localLogCoefficient S X * (2 + A * H / (q : ℝ)) :=
      LOCAL_CONTAMINATION_WIDTH_BOUND S hSlopes X Y q hX2 hXA hXY hY hq hqSq
    _ = 2 * localLogCoefficient S X +
        (localLogCoefficient S X * A / (q : ℝ)) * H := by ring
    _ ≤ _ := add_le_add hbase (mul_le_mul_of_nonneg_right hdiv hH)

/-- A positive linear lower bound only on the requested late windows.
Neither a singular-series target nor a global prefix limit is required. -/
def WindowMargin (F : ℕ → ℕ → ℝ) (g : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ D : ℝ, 0 ≤ D ∧ ∃ K : ℕ, ∀ X Y : ℕ,
    K ≤ X → X < Y → Y ≤ 2 * X →
    D * g X < (Y : ℝ) - (X : ℝ) →
    c * ((Y : ℝ) - (X : ℝ)) ≤ F X Y

def AffineWeightedLogMargin (S : FiniteAffineSystem) : Prop :=
  WindowMargin (fun X Y => affineTailWeightedMass S (X + 1) Y)
    (logGauge (localLogExponent S))

def AffinePrimeLogMargin (S : FiniteAffineSystem) : Prop :=
  WindowMargin (fun X Y => affinePrimePatternMass S (X + 1) Y)
    (logGauge (localLogExponent S))

/-- The margin survives stripping, with a possibly larger window constant
and half the original margin. The reverse uses nonnegativity. -/
theorem AFFINE_WEIGHTED_LOG_MARGIN_IFF_PRIME_MARGIN
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes) :
    AffineWeightedLogMargin S ↔ AffinePrimeLogMargin S := by
  constructor
  · intro h
    obtain ⟨c, hc, D, hD, K, hK⟩ := h
    obtain ⟨B, hB, J, hJ⟩ :=
      LOCAL_CONTAMINATION_LOG_ABSORPTION S hSlopes (c / 4) (by positivity)
    let g := logGauge (localLogExponent S)
    let T : ℝ := D + 4 * B / c
    have hT : 0 ≤ T := by dsimp [T]; positivity
    refine ⟨c / 2, by positivity, T, hT, max K (max J 1), ?_⟩
    intro X Y hX hXY hY hWidth
    have hKX : K ≤ X := by omega
    have hJX : J ≤ X := by omega
    have hx1 : 1 ≤ X := by omega
    have hg : 0 ≤ g X := (le_trans zero_le_one
      (logGauge_ge_one (localLogExponent S) X hx1))
    have hW : T * g X < (Y : ℝ) - (X : ℝ) := hWidth
    have hDT : D ≤ T := by
      dsimp [T]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) hB) hc.le)
    have hT2 : 4 * B / c ≤ T := by dsimp [T]; linarith
    have hDwin := (mul_le_mul_of_nonneg_right hDT hg).trans_lt hW
    have hBwin := (mul_le_mul_of_nonneg_right hT2 hg).trans_lt hW
    have hscale : c / 4 * (4 * B / c) = B := by
      field_simp [hc.ne'] <;> ring
    have hAbs := mul_lt_mul_of_pos_left hBwin (show 0 < c / 4 by positivity)
    rw [← mul_assoc, hscale] at hAbs
    have hMass := hK X Y hKX hXY hY hDwin
    have hCont := hJ X Y hJX hXY hY
    have hCont' : affinePrimePowerContamination S (X + 1) Y ≤
        B * g X + c / 4 * ((Y : ℝ) - (X : ℝ)) := hCont
    have hs := affineTailWeightedMass_decomposition S (X + 1) Y
    linarith only [hMass, hCont', hAbs, hs]
  · rintro ⟨c, hc, D, hD, K, hK⟩
    refine ⟨c, hc, D, hD, K, ?_⟩
    intro X Y hX hXY hY hWidth
    have hp := hK X Y hX hXY hY hWidth
    have hs := affineTailWeightedMass_decomposition S (X + 1) Y
    have hn := affinePrimePowerContamination_nonneg S (X + 1) Y
    linarith only [hp, hs, hn]

theorem AFFINE_PRIME_LOG_MARGIN_TO_WINDOWS
    (S : FiniteAffineSystem) (h : AffinePrimeLogMargin S) :
    GaugeWindowHits S.PrimePatternAt (logGauge (localLogExponent S)) := by
  obtain ⟨c, hc, D, hD, K, hK⟩ := h
  refine ⟨D, hD, K, ?_⟩
  intro X Y hX hXY hY hWidth
  have hlen : 0 < (Y : ℝ) - (X : ℝ) :=
    sub_pos.mpr (by exact_mod_cast hXY)
  have hp : 0 < affinePrimePatternMass S (X + 1) Y :=
    (mul_pos hc hlen).trans_le (hK X Y hX hXY hY hWidth)
  have hs := affineTailWeightedMass_decomposition S (X + 1) Y
  have hd : affinePrimePowerContamination S (X + 1) Y <
      affineTailWeightedMass S (X + 1) Y := by linarith only [hp, hs]
  obtain ⟨n, hn, hnY, hPrime⟩ :=
    PRIME_POWER_DOMINATION_TO_PATTERN_IN_WINDOW S (X + 1) Y hd
  exact ⟨n, by omega, hnY, hPrime⟩

theorem AFFINE_WEIGHTED_LOG_MARGIN_TO_LEAST_GAP
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (h : AffineWeightedLogMargin S) :
    GaugeLeastGap S.PrimePatternAt (logGauge (localLogExponent S)) :=
  LOG_WINDOWS_TO_LEAST_GAP S.PrimePatternAt _
    (AFFINE_PRIME_LOG_MARGIN_TO_WINDOWS S
      ((AFFINE_WEIGHTED_LOG_MARGIN_IFF_PRIME_MARGIN S hSlopes).mp h))

/-- A stronger global log-rate is an optional way to supply the local
margin. It is not required by the preceding receiving theorem. -/
def AffinePrefixLogRate (S : FiniteAffineSystem) (σ : ℝ) (m : ℕ) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧ ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
    affinePrefixError S σ X ≤ E * logGauge m X

theorem AFFINE_PREFIX_LOG_RATE_TO_LOCAL_MARGIN
    (S : FiniteAffineSystem) (σ : ℝ) (hσ : 0 < σ)
    (h : AffinePrefixLogRate S σ (localLogExponent S)) :
    AffineWeightedLogMargin S := by
  obtain ⟨E, hE, K, hK⟩ := h
  let m := localLogExponent S
  let D : ℝ := E * (1 + (2 : ℝ) ^ m) / (σ / 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨σ / 2, by positivity, D, hD, max K 2, ?_⟩
  intro X Y hX hXY hY hWidth
  have hKX : K ≤ X := by omega
  have hX2 : 2 ≤ X := by omega
  have hErrX := hK X hKX
  have hErrY := hK Y (hKX.trans hXY.le)
  have hGY := logGauge_dyadic_le m X Y hX2 hXY.le hY
  have hErrY' := hErrY.trans (mul_le_mul_of_nonneg_left hGY hE)
  have hDσ : σ / 2 * D = E * (1 + (2 : ℝ) ^ m) := by
    dsimp [D]
    field_simp [hσ.ne'] <;> ring
  have hw : D * logGauge m X < (Y : ℝ) - (X : ℝ) := hWidth
  have hScaled := mul_lt_mul_of_pos_left hw (show 0 < σ / 2 by positivity)
  rw [← mul_assoc, hDσ] at hScaled
  have hx : S.weightedCorrelation X - σ * (X : ℝ) ≤
      affinePrefixError S σ X := le_abs_self _
  have hy : -(S.weightedCorrelation Y - σ * (Y : ℝ)) ≤
      affinePrefixError S σ Y := neg_le_abs _
  have hs := weightedCorrelation_window_split S X Y hXY.le
  change affinePrefixError S σ X ≤ E * logGauge m X at hErrX
  nlinarith only [hErrX, hErrY', hx, hy, hs, hScaled]

end MasterPackage.AffineLocalLogMargin_uncompiled
