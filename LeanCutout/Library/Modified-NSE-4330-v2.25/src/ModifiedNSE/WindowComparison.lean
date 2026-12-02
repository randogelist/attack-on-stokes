import ModifiedNSE.Fourier

/-! Comparing cutoff charges with an actual trajectory on preterminal windows. -/

set_option autoImplicit false

namespace ModifiedNSE.WindowComparison
noncomputable section
open Filter
open scoped ENNReal

def peak (q : ℕ → ℝ → ℝ≥0∞) (H : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨆ t : Set.Icc (0 : ℝ) H, q N t.val

def peakLimit (q : ℕ → ℝ → ℝ≥0∞) (H : ℝ) : ℝ≥0∞ :=
  atTop.liminf (peak q H)

def normalizedPeak (q : ℕ → ℝ → ℝ≥0∞) (ν H : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt H / (ν * Real.sqrt ν)) * peakLimit q H

/-- A fixed finite error suffices. Upper control is uniform on each compact
smooth window. Lower control is required only at each single preterminal time. -/
structure Inputs (q : ℕ → ℝ → ℝ≥0∞) (a : ℝ → ℝ≥0∞) (τ : ℝ≥0∞) : Prop where
  compact : ∀ H : ℝ, 0 ≤ H → ENNReal.ofReal H < τ →
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ t ∈ Set.Icc (0 : ℝ) H, a t ≤ B
  upper : ∀ H : ℝ, 0 ≤ H → ENNReal.ofReal H < τ →
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) H, q N t ≤ a t + 1
  lower : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ →
    ∀ᶠ N : ℕ in atTop, a t ≤ q N t + 1
  barrier : τ < ⊤ → ∀ B : ℝ≥0∞, B < ⊤ →
    ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < τ ∧ B < a t

variable {q : ℕ → ℝ → ℝ≥0∞} {a : ℝ → ℝ≥0∞} {τ : ℝ≥0∞}

theorem peak_lt_top_iff_before (w : Inputs q a τ) (H : ℝ) (hH : 0 ≤ H) :
    peakLimit q H < ⊤ ↔ ENNReal.ofReal H < τ := by
  constructor
  · intro hlim
    by_contra hbad
    have hτH : τ ≤ ENNReal.ofReal H := le_of_not_gt hbad
    have hτ : τ < ⊤ := lt_of_le_of_lt hτH ENNReal.ofReal_lt_top
    obtain ⟨B, hB, hfinite⟩ := exists_between hlim
    obtain ⟨t, ht, htτ, hlarge⟩ := w.barrier hτ (B + 1)
      (ENNReal.add_lt_top.mpr ⟨hfinite, by norm_num⟩)
    have htH : t ≤ H := by
      by_contra! bad
      exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal bad.le)) (htτ.trans_le hτH)
    have hsmall : ∃ᶠ N : ℕ in atTop, peak q H N < B :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hB
    obtain ⟨N, hN, hlower⟩ := (hsmall.and_eventually (w.lower t ht htτ)).exists
    have hpeak : q N t ≤ peak q H N :=
      le_iSup (fun s : Set.Icc (0 : ℝ) H => q N s.val) ⟨t, ht, htH⟩
    exact (not_lt_of_ge (hlower.trans (add_le_add (hpeak.trans hN.le) (le_refl (1 : ℝ≥0∞))))) hlarge
  · intro hbefore
    obtain ⟨B, hB, hbound⟩ := w.compact H hH hbefore
    have hupper : ∀ᶠ N : ℕ in atTop, peak q H N ≤ B + 1 := by
      filter_upwards [w.upper H hH hbefore] with N hN
      exact iSup_le (fun t : Set.Icc (0 : ℝ) H =>
        (hN t.val t.property).trans (add_le_add (hbound t.val t.property) (le_refl (1 : ℝ≥0∞))))
    exact lt_of_le_of_lt (liminf_le_of_frequently_le' hupper.frequently)
      (ENNReal.add_lt_top.mpr ⟨hB, by norm_num⟩)

theorem normalizedPeak_lt_top_iff_before (w : Inputs q a τ) {ν H : ℝ}
    (hν : 0 < ν) (hH : 0 < H) :
    normalizedPeak q ν H < ⊤ ↔ ENNReal.ofReal H < τ := by
  have hpos : 0 < Real.sqrt H / (ν * Real.sqrt ν) :=
    div_pos (Real.sqrt_pos.2 hH) (mul_pos hν (Real.sqrt_pos.2 hν))
  unfold normalizedPeak
  constructor
  · intro h
    exact (peak_lt_top_iff_before w H hH.le).mp
      (ENNReal.lt_top_of_mul_ne_top_right h.ne (ENNReal.ofReal_pos.mpr hpos).ne')
  · intro h
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((peak_lt_top_iff_before w H hH.le).mpr h)

theorem finite_iff_global (w : Inputs q a τ) :
    (∀ n : ℕ, peakLimit q ((n : ℝ) + 1) < ⊤) ↔ τ = ⊤ := by
  constructor
  · intro hall
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_gt τ.toReal
    have hb := (peak_lt_top_iff_before w ((n : ℝ) + 1) (by positivity)).mp (hall n)
    have hle : τ ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
      calc
        τ = ENNReal.ofReal τ.toReal := (ENNReal.ofReal_toReal hne).symm
        _ ≤ ENNReal.ofReal ((n : ℝ) + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    exact (not_lt_of_ge hle) hb
  · intro htop n
    apply (peak_lt_top_iff_before w ((n : ℝ) + 1) (by positivity)).mpr
    rw [htop]
    exact ENNReal.ofReal_lt_top

theorem normalized_finite_iff_global (w : Inputs q a τ) {ν : ℝ} (hν : 0 < ν) :
    (∀ n : ℕ, normalizedPeak q ν ((n : ℝ) + 1) < ⊤) ↔ τ = ⊤ := by
  have each (n : ℕ) :
      normalizedPeak q ν ((n : ℝ) + 1) < ⊤ ↔ peakLimit q ((n : ℝ) + 1) < ⊤ :=
    (normalizedPeak_lt_top_iff_before (H := (n : ℝ) + 1) w hν (by positivity)).trans
      (peak_lt_top_iff_before w ((n : ℝ) + 1) (by positivity)).symm
  exact ⟨fun h => (finite_iff_global w).mp (fun n => (each n).mp (h n)),
    fun h n => (each n).mpr ((finite_iff_global w).mpr h n)⟩

end
end ModifiedNSE.WindowComparison
