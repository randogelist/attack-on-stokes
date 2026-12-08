import MasterPackage.LogarithmicWindowReceiver_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.SelectedGaugeWindowEdges_uncompiled

open RelativePrimePatternGaps_uncompiled
open LogarithmicWindowReceiver_uncompiled

/-! UNCOMPILED. Select one rounded window at each start. The equivalent
least-gap formulation requires no density assumption. Sublinearity is
only used for comparison with the earlier all-dyadic-window receiver. -/

def selectedWidth (g : ℕ → ℝ) (D : ℝ) (X : ℕ) : ℕ :=
  Nat.floor (D * g X) + 1

theorem selectedWidth_pos (g : ℕ → ℝ) (D : ℝ) (X : ℕ) :
    0 < selectedWidth g D X := by
  unfold selectedWidth
  omega

theorem selectedWidth_gt (g : ℕ → ℝ) (D : ℝ) (X : ℕ) :
    D * g X < (selectedWidth g D X : ℝ) := by
  simpa only [selectedWidth, Nat.cast_add, Nat.cast_one] using
    Nat.lt_floor_add_one (D * g X)

theorem selectedWidth_le (g : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (X : ℕ) (hg : 1 ≤ g X) :
    (selectedWidth g D X : ℝ) ≤ (D + 1) * g X := by
  have hn : 0 ≤ D * g X := mul_nonneg hD (by linarith)
  unfold selectedWidth
  push_cast
  calc
    _ ≤ D * g X + 1 := add_le_add_right (Nat.floor_le hn) 1
    _ ≤ _ := by linarith only [hg]

def SelectedGaugeHits (p : ℕ → Prop) (g : ℕ → ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
    ∃ n : ℕ, X < n ∧ n ≤ X + selectedWidth g D X ∧ p n

theorem SELECTED_GAUGE_HITS_IFF_LEAST_GAP
    (p : ℕ → Prop) (g : ℕ → ℝ)
    (hg : ∀ X : ℕ, 1 ≤ X → 1 ≤ g X) :
    SelectedGaugeHits p g ↔ GaugeLeastGap p g := by
  constructor
  · rintro ⟨D, hD, K, hK⟩
    have hC : CofinalHits p := by
      intro R
      obtain ⟨n, hn, _hnY, hp⟩ := hK (max K R) (le_max_left K R)
      exact ⟨n, (le_max_right K R).trans hn.le, hp⟩
    refine ⟨hC, D + 1, by linarith, max K 1, ?_⟩
    intro X hX
    obtain ⟨n, hn, hnY, hp⟩ := hK X ((le_max_left K 1).trans hX)
    have hnext : (nextHit p hC X : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (nextHit_le p hC X n hn hp)
    have hnr : (n : ℝ) ≤ (X : ℝ) + (selectedWidth g D X : ℝ) := by
      exact_mod_cast hnY
    have hw := selectedWidth_le g D hD X (hg X ((le_max_right K 1).trans hX))
    linarith only [hnext, hnr, hw]
  · rintro ⟨hC, C, hCpos, K, hK⟩
    refine ⟨C, hCpos.le, K, ?_⟩
    intro X hX
    have hs := nextHit_spec p hC X
    have hbound := hK X hX
    have hw := selectedWidth_gt g C X
    have hu : (nextHit p hC X : ℝ) ≤ (X : ℝ) + (selectedWidth g C X : ℝ) := by
      linarith only [hbound, hw]
    exact ⟨nextHit p hC X, hs.1, by exact_mod_cast hu, hs.2⟩

theorem LEAST_GAP_TO_ALL_GAUGE_WINDOWS
    (p : ℕ → Prop) (g : ℕ → ℝ) (h : GaugeLeastGap p g) :
    GaugeWindowHits p g := by
  obtain ⟨hC, C, hCpos, K, hK⟩ := h
  refine ⟨C, hCpos.le, K, ?_⟩
  intro X Y hX hXY _hY hWidth
  have hs := nextHit_spec p hC X
  have hu : (nextHit p hC X : ℝ) ≤ (Y : ℝ) := by
    linarith only [hK X hX, hWidth]
  exact ⟨nextHit p hC X, hs.1, by exact_mod_cast hu, hs.2⟩

theorem SELECTED_LOG_WINDOWS_IFF_ALL_LOG_WINDOWS (p : ℕ → Prop) (m : ℕ) :
    SelectedGaugeHits p (logGauge m) ↔ GaugeWindowHits p (logGauge m) := by
  constructor
  · intro h
    exact LEAST_GAP_TO_ALL_GAUGE_WINDOWS _ _
      ((SELECTED_GAUGE_HITS_IFF_LEAST_GAP _ _ (logGauge_ge_one m)).mp h)
  · intro h
    exact (SELECTED_GAUGE_HITS_IFF_LEAST_GAP _ _ (logGauge_ge_one m)).mpr
      (LOG_WINDOWS_TO_LEAST_GAP p m h)

/-- The selected upper endpoint lies inside the dyadic block eventually. -/
theorem selectedLogWidth_le_start (m : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ K : ℕ, ∀ X : ℕ, K ≤ X → selectedWidth (logGauge m) D X ≤ X := by
  obtain ⟨K, hK⟩ := logGauge_sublinear m (D + 1) (by linarith)
  refine ⟨max K 1, ?_⟩
  intro X hX
  have h1 := (le_max_right K 1).trans hX
  have hw := selectedWidth_le (logGauge m) D hD X (logGauge_ge_one m X h1)
  exact_mod_cast (hw.trans (hK X ((le_max_left K 1).trans hX)))

end MasterPackage.SelectedGaugeWindowEdges_uncompiled
