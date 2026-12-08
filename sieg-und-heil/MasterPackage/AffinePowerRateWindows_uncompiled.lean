import MasterPackage.AffineFiniteWindowError_uncompiled
import MasterPackage.RelativePrimePatternGaps_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.AffinePowerRateWindows_uncompiled

open ChallengerDefinitions
open AffinePrimePowerStrippingV31
open AffinePrimePowerNativeBoundV32
open AffineFiniteWindowError_uncompiled
open RelativePrimePatternGaps_uncompiled

/-! UNCOMPILED. V32 implies that contamination is eventually O(X^theta)
for every theta > 1/2. If the literal weighted correlation has an
independent error bound of the same order, all sufficiently late windows
with width larger than an explicit multiple of X^theta have a prime hit.
The result is conditional on the correlation rate, not on RH alone. -/

theorem affineEnvelope_ge_self (S : FiniteAffineSystem) (X : ℕ) :
    X ≤ affineEnvelope S X := by
  -- A positive natural coefficient is at least one.
  have hA : 1 ≤ affineEnvelopeCoefficient S := affineEnvelopeCoefficient_pos S
  have h' := Nat.mul_le_mul_right (X + 1) hA
  simp only [one_mul] at h'
  exact (Nat.le_succ X).trans h'

theorem affineEnvelope_tendsto_real (S : FiniteAffineSystem) :
    Tendsto (fun X : ℕ => (affineEnvelope S X : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨N, hN⟩ := exists_nat_ge b
  exact eventually_atTop.2 ⟨N, fun X hX =>
    hN.trans (by exact_mod_cast (hX.trans (affineEnvelope_ge_self S X)))⟩

theorem affineEnvelope_le_linear (S : FiniteAffineSystem) (X : ℕ)
    (hX : 1 ≤ X) :
    (affineEnvelope S X : ℝ) ≤
      (2 * (affineEnvelopeCoefficient S : ℝ)) * (X : ℝ) := by
  have hx : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hA : 0 ≤ (affineEnvelopeCoefficient S : ℝ) := by positivity
  unfold affineEnvelope
  push_cast
  have hh := mul_le_mul_of_nonneg_left (show (X : ℝ) + 1 ≤ 2 * (X : ℝ) by linarith) hA
  linarith only [hh]

/-- Absorb the fixed logarithmic power into any positive extra exponent.
The coefficient and cutoff are existential, not effective numerical values. -/
theorem CONTAMINATION_ENVELOPE_POWER_BOUND
    (S : FiniteAffineSystem) (C θ : ℝ)
    (hC : 0 ≤ C) (hθ : (1 / 2 : ℝ) < θ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
      contaminationEnvelope S C X ≤ D * (X : ℝ) ^ θ := by
  let k := S.forms.card - 1
  let D0 : ℝ := (S.forms.card : ℝ) * C
  have hD0 : 0 ≤ D0 := by dsimp [D0]; positivity
  have hθ0 : 0 ≤ θ := by linarith
  have hδ : 0 < θ - 1 / 2 := by linarith
  have hsmall : ∀ᶠ y : ℝ in atTop,
      ‖Real.log y ^ (k : ℝ)‖ ≤
        (1 : ℝ) * ‖y ^ (θ - 1 / 2)‖ :=
    (Real.isLittleO_log_rpow_rpow_atTop (s := θ - 1 / 2)
      (k : ℝ) hδ).bound zero_lt_one
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((affineEnvelope_tendsto_real S).eventually hsmall)
  let A : ℝ := 2 * (affineEnvelopeCoefficient S : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨D0 * A ^ θ, mul_nonneg hD0 (Real.rpow_nonneg hA _),
    max K 1, ?_⟩
  intro X hX
  let y : ℝ := (affineEnvelope S X : ℝ)
  have hy : 0 < y := by
    exact_mod_cast (affineEnvelope_pos S X)
  have hy1 : (1 : ℝ) ≤ y := by
    exact_mod_cast (show 1 ≤ affineEnvelope S X from affineEnvelope_pos S X)
  have hlog : 0 ≤ Real.log y := Real.log_nonneg hy1
  have h := hK X ((le_max_left K 1).trans hX)
  change ‖Real.log y ^ (k : ℝ)‖ ≤ (1 : ℝ) * ‖y ^ (θ - 1 / 2)‖ at h
  have hpow : Real.log y ^ k ≤ y ^ (θ - 1 / 2) := by
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hlog _),
      abs_of_nonneg (Real.rpow_nonneg hy.le _), one_mul] at h
    exact h
  have henv : y ≤ A * (X : ℝ) :=
    affineEnvelope_le_linear S X ((le_max_right K 1).trans hX)
  have hx0 : 0 ≤ (X : ℝ) := by positivity
  calc
    contaminationEnvelope S C X =
        D0 * (Real.log y ^ k * Real.sqrt y) := by
          unfold contaminationEnvelope
          dsimp [D0, k, y]
          ring
    _ ≤ D0 * (y ^ (θ - 1 / 2) * Real.sqrt y) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)) hD0
    _ = D0 * y ^ θ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy]
      rw [show θ - 1 / 2 + 1 / 2 = θ by ring]
    _ ≤ D0 * (A * (X : ℝ)) ^ θ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le henv hθ0) hD0
    _ = (D0 * A ^ θ) * (X : ℝ) ^ θ := by
      rw [Real.mul_rpow hA hx0]
      ring

theorem NATIVE_CONTAMINATION_POWER_BOUND
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (θ : ℝ) (hθ : (1 / 2 : ℝ) < θ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
      affinePrimePowerContamination S 1 X ≤ D * (X : ℝ) ^ θ := by
  obtain ⟨C, hC, hB⟩ := EXISTS_NATIVE_CONTAMINATION_ENVELOPE
  obtain ⟨D, hD, K, hK⟩ :=
    CONTAMINATION_ENVELOPE_POWER_BOUND S C θ hC.le hθ
  exact ⟨D, hD, K, fun X hX => (hB S X hSlopes).trans (hK X hX)⟩

def AffinePrefixPowerRate
    (S : FiniteAffineSystem) (σ θ : ℝ) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧ ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
    affinePrefixError S σ X ≤ E * (X : ℝ) ^ θ

/-- Every window lying in [X,2X] whose width exceeds the error scale
contains a genuine prime pattern. No ceiling or rounding convention is
hidden: X and Y are natural endpoints. -/
theorem AFFINE_POWER_RATE_TO_WINDOW_HIT
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (σ θ : ℝ) (hσ : 0 < σ) (hθ : (1 / 2 : ℝ) < θ)
    (hRate : AffinePrefixPowerRate S σ θ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ K : ℕ, ∀ X Y : ℕ,
      K ≤ X → X < Y → Y ≤ 2 * X →
      D * (X : ℝ) ^ θ < (Y : ℝ) - (X : ℝ) →
      ∃ n : ℕ, X < n ∧ n ≤ Y ∧ S.PrimePatternAt n := by
  obtain ⟨E, hE, K, hK⟩ := hRate
  obtain ⟨B, hB, J, hJ⟩ := NATIVE_CONTAMINATION_POWER_BOUND S hSlopes θ hθ
  let D : ℝ := (E + (E + B) * (2 : ℝ) ^ θ) / σ
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  refine ⟨D, hD, max K J, ?_⟩
  intro X Y hX hXY hY2 hWidth
  have hKX := (le_max_left K J).trans hX
  have hJX := (le_max_right K J).trans hX
  have hKX' := hK X hKX
  have hKY := hK Y (hKX.trans hXY.le)
  have hJY := hJ Y (hJX.trans hXY.le)
  have hy0 : 0 ≤ (Y : ℝ) := by positivity
  have hx0 : 0 ≤ (X : ℝ) := by positivity
  have hYr : (Y : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hY2
  have hpow : (Y : ℝ) ^ θ ≤ (2 : ℝ) ^ θ * (X : ℝ) ^ θ := by
    calc
      _ ≤ (2 * (X : ℝ)) ^ θ :=
        Real.rpow_le_rpow hy0 hYr (by linarith)
      _ = _ := Real.mul_rpow (by norm_num) hx0
  have hEB := mul_le_mul_of_nonneg_left hpow (add_nonneg hE hB)
  have hBudget : affinePrefixError S σ X + affinePrefixError S σ Y +
      affinePrimePowerContamination S 1 Y ≤
      (E + (E + B) * (2 : ℝ) ^ θ) * (X : ℝ) ^ θ := by
    calc
      _ ≤ E * (X : ℝ) ^ θ + (E + B) * (Y : ℝ) ^ θ := by nlinarith only [hKX', hKY, hJY]
      _ ≤ E * (X : ℝ) ^ θ + (E + B) * ((2 : ℝ) ^ θ * (X : ℝ) ^ θ) :=
        add_le_add_left hEB _
      _ = _ := by ring
  have hDσ : σ * D = E + (E + B) * (2 : ℝ) ^ θ := by
    dsimp [D]
    field_simp [hσ.ne'] <;> ring
  have hw := mul_lt_mul_of_pos_left hWidth hσ
  rw [← mul_assoc, hDσ] at hw
  exact FINITE_WINDOW_HIT_OF_ERROR_BUDGET S σ X Y hXY.le (hBudget.trans_lt hw)

/-- A supplied natural width sequence on the above scale bounds the
least next hit. This endpoint keeps rounding, rate, and threshold visible. -/
theorem AFFINE_POWER_RATE_TO_NEXT_HIT_BOUND
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (σ θ : ℝ) (hσ : 0 < σ) (hθ : (1 / 2 : ℝ) < θ)
    (hRate : AffinePrefixPowerRate S σ θ)
    (hC : CofinalHits S.PrimePatternAt) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ K : ℕ, ∀ X H : ℕ,
      K ≤ X → 0 < H → H ≤ X →
      D * (X : ℝ) ^ θ < (H : ℝ) →
      nextHit S.PrimePatternAt hC X ≤ X + H := by
  obtain ⟨D, hD, K, hK⟩ :=
    AFFINE_POWER_RATE_TO_WINDOW_HIT S hSlopes σ θ hσ hθ hRate
  refine ⟨D, hD, K, ?_⟩
  intro X H hX hH hHX hWidth
  have hWidth' : D * (X : ℝ) ^ θ < ((X + H : ℕ) : ℝ) - (X : ℝ) := by
    push_cast
    linarith
  obtain ⟨n, hn, hnY, hp⟩ :=
    hK X (X + H) hX (by omega) (by omega) hWidth'
  exact (nextHit_le S.PrimePatternAt hC X n hn hp).trans hnY

end MasterPackage.AffinePowerRateWindows_uncompiled
