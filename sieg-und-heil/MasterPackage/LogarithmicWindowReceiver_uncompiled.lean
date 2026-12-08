import MasterPackage.AffineLocalPowerAbsorption_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.LogarithmicWindowReceiver_uncompiled

open RelativePrimePatternGaps_uncompiled
open AffineLocalPowerAbsorption_uncompiled

/-! UNCOMPILED. General rounding receiver for an eventually positive,
sublinear gauge. The logarithmic instance is independent of the prime
pattern and does not assume any arithmetic rate. -/

def GaugeWindowHits (p : ℕ → Prop) (g : ℕ → ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∃ K : ℕ, ∀ X Y : ℕ,
    K ≤ X → X < Y → Y ≤ 2 * X →
    D * g X < (Y : ℝ) - (X : ℝ) →
    ∃ n : ℕ, X < n ∧ n ≤ Y ∧ p n

def GaugeLeastGap (p : ℕ → Prop) (g : ℕ → ℝ) : Prop :=
  ∃ hC : CofinalHits p, ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
    ∀ X : ℕ, K ≤ X →
      (nextHit p hC X : ℝ) - (X : ℝ) ≤ C * g X

/-- All sufficiently late windows above the gauge threshold yield a
least-next-hit bound without separately assuming cofinal existence. -/
theorem GAUGE_WINDOWS_TO_LEAST_GAP
    (p : ℕ → Prop) (g : ℕ → ℝ)
    (hOne : ∀ X : ℕ, 1 ≤ X → 1 ≤ g X)
    (hSmall : ∀ C : ℝ, 0 ≤ C →
      ∃ J : ℕ, ∀ X : ℕ, J ≤ X → C * g X ≤ (X : ℝ))
    (h : GaugeWindowHits p g) : GaugeLeastGap p g := by
  obtain ⟨D, hD, K, hK⟩ := h
  obtain ⟨J, hJ⟩ := hSmall (D + 1) (by linarith)
  let N := max K (max J 1)
  have hits : ∀ X : ℕ, N ≤ X →
      ∃ n : ℕ, X < n ∧ p n ∧ (n : ℝ) - (X : ℝ) ≤ (D + 1) * g X := by
    intro X hX
    have hKX : K ≤ X := (le_max_left K (max J 1)).trans hX
    have hJX : J ≤ X :=
      (le_max_left J 1).trans ((le_max_right K (max J 1)).trans hX)
    have h1X : 1 ≤ X :=
      (le_max_right J 1).trans ((le_max_right K (max J 1)).trans hX)
    have hg := hOne X h1X
    have hn0 : 0 ≤ D * g X := mul_nonneg hD (by linarith)
    let H := Nat.floor (D * g X) + 1
    have hH : 0 < H := by dsimp [H]; omega
    have hlo : D * g X < (H : ℝ) := by
      simpa only [H, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (D * g X)
    have hhi : (H : ℝ) ≤ (D + 1) * g X := by
      dsimp [H]
      push_cast
      calc
        _ ≤ D * g X + 1 := add_le_add_right (Nat.floor_le hn0) 1
        _ ≤ _ := by linarith only [hg]
    have hHX : H ≤ X := by exact_mod_cast (hhi.trans (hJ X hJX))
    have hw : D * g X < ((X + H : ℕ) : ℝ) - (X : ℝ) := by
      push_cast
      linarith only [hlo]
    obtain ⟨n, hn, hnY, hp⟩ := hK X (X + H) hKX
      (by omega) (by omega) hw
    have hnr : (n : ℝ) ≤ (X : ℝ) + (H : ℝ) := by exact_mod_cast hnY
    exact ⟨n, hn, hp, by linarith only [hnr, hhi]⟩
  have hC : CofinalHits p := by
    intro R
    obtain ⟨n, hn, hp, _⟩ := hits (max N R) (le_max_left N R)
    exact ⟨n, (le_max_right N R).trans hn.le, hp⟩
  refine ⟨hC, D + 1, by linarith, N, ?_⟩
  intro X hX
  obtain ⟨n, hn, hp, hBound⟩ := hits X hX
  have hle : (nextHit p hC X : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (nextHit_le p hC X n hn hp)
  linarith only [hle, hBound]

/-- Add one to avoid a vanishing rounding scale at X=1. -/
def logGauge (m X : ℕ) : ℝ := 1 + (2 * Real.log (X : ℝ)) ^ m

theorem logGauge_ge_one (m X : ℕ) (hX : 1 ≤ X) : 1 ≤ logGauge m X := by
  have hl : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  unfold logGauge
  linarith only [pow_nonneg (show 0 ≤ 2 * Real.log (X : ℝ) by positivity) m]

theorem logGauge_sublinear (m : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℕ, ∀ X : ℕ, K ≤ X → C * logGauge m X ≤ (X : ℝ) := by
  obtain ⟨J, hJ⟩ := scaled_log_power_le_power C m 1 (1 / 2)
    hC zero_lt_one (by norm_num)
  obtain ⟨R, hR⟩ := exists_nat_ge (2 * C)
  refine ⟨max J R, ?_⟩
  intro X hX
  have ha := hJ X ((le_max_left J R).trans hX)
  rw [Real.rpow_one] at ha
  have hb : 2 * C ≤ (X : ℝ) :=
    hR.trans (by exact_mod_cast ((le_max_right J R).trans hX))
  unfold logGauge
  nlinarith only [ha, hb]

/-- Uniform doubling comparison for the logarithmic gauge. -/
theorem logGauge_dyadic_le (m X Y : ℕ) (hX : 2 ≤ X)
    (hXY : X ≤ Y) (hY : Y ≤ 2 * X) :
    logGauge m Y ≤ (2 : ℝ) ^ m * logGauge m X := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hy : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hYsq : Y ≤ X * X := hY.trans (Nat.mul_le_mul_right X hX)
  have hlog : Real.log (Y : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    calc
      _ ≤ Real.log ((X : ℝ) * (X : ℝ)) :=
        Real.log_le_log hy (by exact_mod_cast hYsq)
      _ = _ := by rw [Real.log_mul hx.ne' hx.ne']; ring
  have hlogY0 : 0 ≤ Real.log (Y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))
  have hp : (2 * Real.log (Y : ℝ)) ^ m ≤
      (2 * (2 * Real.log (X : ℝ))) ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hlog]) _
  rw [mul_pow] at hp
  have hOne : (1 : ℝ) ≤ (2 : ℝ) ^ m := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [pow_succ]; linarith
  unfold logGauge
  nlinarith only [hp, hOne]

theorem LOG_WINDOWS_TO_LEAST_GAP (p : ℕ → Prop) (m : ℕ)
    (h : GaugeWindowHits p (logGauge m)) : GaugeLeastGap p (logGauge m) :=
  GAUGE_WINDOWS_TO_LEAST_GAP p (logGauge m) (logGauge_ge_one m)
    (logGauge_sublinear m) h

end MasterPackage.LogarithmicWindowReceiver_uncompiled
