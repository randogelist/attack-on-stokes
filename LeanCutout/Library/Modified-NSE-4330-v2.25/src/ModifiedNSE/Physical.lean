import ModifiedNSE.Fourier
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Fourier charge of a periodic physical velocity in arbitrary dimension.
All sums and peaks can take the value infinity. The continuation and Sobolev
estimates are named hypotheses on one maximal solution. -/

set_option autoImplicit false

namespace ModifiedNSE.Physical
noncomputable section
open Set MeasureTheory
open scoped ENNReal

abbrev Field (d : ℕ) := UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)
abbrev Velocity (d : ℕ) := ℝ → Field d

/-- Normalized Fourier coefficient of the i-th real velocity component. -/
def coeff {d : ℕ} (v : Field d) : Coeff d :=
  fun k i => UnitAddTorus.mFourierCoeff (fun x => ((v x i : ℝ) : ℂ)) k

/-- Squared homogeneous Sobolev charge of order (d−1)/2. Erasing frequency
zero matters also in dimension one, where the exponent is zero. -/
def charge {d : ℕ} (v : Field d) : ℝ≥0∞ :=
  ⨆ s : Finset (Mode d), ENNReal.ofReal (spectralSquare (s.erase 0) (coeff v))

theorem partial_charge_le {d : ℕ} (v : Field d) (s : Finset (Mode d)) :
    ENNReal.ofReal (spectralSquare (s.erase 0) (coeff v)) ≤ charge v :=
  le_iSup (fun z : Finset (Mode d) => ENNReal.ofReal (spectralSquare (z.erase 0) (coeff v))) s

/-- A finite bound on the full series is exactly one bound on every finite partial sum. -/
theorem charge_le_iff {d : ℕ} {v : Field d} {K : ℝ≥0∞} :
    charge v ≤ K ↔ ∀ s : Finset (Mode d),
      ENNReal.ofReal (spectralSquare (s.erase 0) (coeff v)) ≤ K :=
  iSup_le_iff

/-- The closed observation window contains only times at which the solution exists. -/
def profilePeak (q : ℝ → ℝ≥0∞) (τ : ℝ≥0∞) (H : ℝ) : ℝ≥0∞ :=
  ⨆ t : {t : ℝ // t ∈ Icc 0 H ∧ ENNReal.ofReal t < τ}, q t.val

def peak {d : ℕ} (u : Velocity d) (τ : ℝ≥0∞) (H : ℝ) : ℝ≥0∞ :=
  profilePeak (fun t => charge (u t)) τ H

theorem profilePeak_mono (q : ℝ → ℝ≥0∞) (τ : ℝ≥0∞) {H J : ℝ} (h : H ≤ J) :
    profilePeak q τ H ≤ profilePeak q τ J := by
  apply iSup_le
  intro t
  exact le_iSup (fun s : {s : ℝ // s ∈ Icc 0 J ∧ ENNReal.ofReal s < τ} => q s.val)
    ⟨t.val, ⟨t.property.1.1, t.property.1.2.trans h⟩, t.property.2⟩

/-- Integer horizons suffice for any profile, even before applying a PDE criterion. -/
theorem integer_windows_iff_all (q : ℝ → ℝ≥0∞) (τ : ℝ≥0∞) :
    (∀ n : ℕ, profilePeak q τ ((n : ℝ) + 1) < ⊤) ↔
      (∀ H : ℝ, 0 < H → profilePeak q τ H < ⊤) := by
  constructor
  · intro hn H _
    obtain ⟨n, h⟩ := exists_nat_gt H
    exact (profilePeak_mono q τ (show H ≤ (n : ℝ) + 1 by linarith)).trans_lt (hn n)
  · intro h n
    exact h ((n : ℝ) + 1) (by positivity)

/-- Only smooth, compact intervals strictly below the maximal lifetime appear. -/
def CompactWindowBounds (q : ℝ → ℝ≥0∞) (τ : ℝ≥0∞) : Prop :=
  ∀ H : ℝ, 0 ≤ H → ENNReal.ofReal H < τ →
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ t ∈ Icc (0 : ℝ) H, q t ≤ K

/-- Smooth-window continuity and slice finiteness supply the compact bounds. -/
theorem compactWindowBounds_of_continuous {q : ℝ → ℝ≥0∞} {τ : ℝ≥0∞}
    (hfinite : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → q t < ⊤)
    (hcont : ∀ H : ℝ, 0 ≤ H → ENNReal.ofReal H < τ →
      ContinuousOn (fun t => (q t).toReal) (Icc 0 H)) :
    CompactWindowBounds q τ := by
  intro H hH hbefore
  obtain ⟨B, hb⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) H)).bddAbove_image
    (hcont H hH hbefore)
  refine ⟨ENNReal.ofReal B, ENNReal.ofReal_lt_top, ?_⟩
  intro t ht
  have hf := hfinite t ht.1 ((ENNReal.ofReal_le_ofReal ht.2).trans_lt hbefore)
  calc
    q t = ENNReal.ofReal (q t).toReal := (ENNReal.ofReal_toReal hf.ne).symm
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (hb ⟨t, ht, rfl⟩)

/-- The finite-lifetime blow-up alternative is about the solution's spatial charge. -/
def ChargeEscapes (q : ℝ → ℝ≥0∞) (τ : ℝ≥0∞) : Prop :=
  τ < ⊤ → ∀ K : ℝ≥0∞, K < ⊤ → ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < τ ∧ K < q t

/-- A bound on q throughout a finite maximal interval bounds its Serrin
integral by C times the length of the interval times the square of that bound. -/
theorem barrier_of_serrin {q ρ : ℝ → ℝ≥0∞} {τ C : ℝ≥0∞} (hC : C < ⊤)
    (embed : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ρ t ≤ C * (q t) ^ 2)
    (singular : τ < ⊤ → (∫⁻ t in Ico 0 τ.toReal, ρ t) = ⊤) :
    ChargeEscapes q τ := by
  intro hτ K hK
  by_contra hnone
  have hbound : ∀ t ∈ Ico (0 : ℝ) τ.toReal, ρ t ≤ C * K ^ 2 := by
    intro t ht
    have htτ := (ENNReal.ofReal_lt_iff_lt_toReal ht.1 hτ.ne).mpr ht.2
    have hq : q t ≤ K := le_of_not_gt (fun h => hnone ⟨t, ht.1, htτ, h⟩)
    exact (embed t ht.1 htτ).trans (mul_le_mul' (le_refl C) (pow_le_pow_left' hq 2))
  have hi : (∫⁻ t in Ico (0 : ℝ) τ.toReal, ρ t) ≤
      (∫⁻ _t in Ico (0 : ℝ) τ.toReal, C * K ^ 2) :=
    setLIntegral_mono measurable_const hbound
  rw [setLIntegral_const] at hi
  exact (hi.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top hC (ENNReal.pow_lt_top hK)) measure_Ico_lt_top)).ne (singular hτ)

theorem profile_peak_lt_top_iff_before {q : ℝ → ℝ≥0∞} {τ : ℝ≥0∞}
    (smooth : CompactWindowBounds q τ) (barrier : ChargeEscapes q τ) (H : ℝ) (hH : 0 ≤ H) :
    profilePeak q τ H < ⊤ ↔ ENNReal.ofReal H < τ := by
  constructor
  · intro hp
    by_contra h
    have hle : τ ≤ ENNReal.ofReal H := le_of_not_gt h
    obtain ⟨t, ht, htτ, hlarge⟩ :=
      barrier (hle.trans_lt ENNReal.ofReal_lt_top) (profilePeak q τ H) hp
    have htH := ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp (htτ.trans_le hle)).le
    have hbound : q t ≤ profilePeak q τ H :=
      le_iSup (fun s : {s : ℝ // s ∈ Icc 0 H ∧ ENNReal.ofReal s < τ} => q s.val)
        ⟨t, ⟨ht, htH⟩, htτ⟩
    exact (not_lt_of_ge hbound) hlarge
  · intro hbefore
    obtain ⟨K, hK, hbound⟩ := smooth H hH hbefore
    have hp : profilePeak q τ H ≤ K := iSup_le (fun t => hbound t.val t.property.1)
    exact hp.trans_lt hK

theorem all_profile_windows_iff_global {q : ℝ → ℝ≥0∞} {τ : ℝ≥0∞}
    (smooth : CompactWindowBounds q τ) (barrier : ChargeEscapes q τ) :
    (∀ H : ℝ, 0 < H → profilePeak q τ H < ⊤) ↔ τ = ⊤ := by
  constructor
  · intro h
    by_contra hne
    let H := τ.toReal + 1
    have hH : 0 < H := by dsimp [H]; linarith [ENNReal.toReal_nonneg (a := τ)]
    have hbefore := (profile_peak_lt_top_iff_before smooth barrier H hH.le).mp (h H hH)
    have hle : τ ≤ ENNReal.ofReal H := by
      calc
        τ = ENNReal.ofReal τ.toReal := (ENNReal.ofReal_toReal hne).symm
        _ ≤ ENNReal.ofReal H := ENNReal.ofReal_le_ofReal (by dsimp [H]; linarith)
    exact (not_lt_of_ge hle) hbefore
  · intro htop H hH
    apply (profile_peak_lt_top_iff_before smooth barrier H hH.le).mpr
    rw [htop]
    exact ENNReal.ofReal_lt_top

/-- Fourth power of the spatial L^(2d) norm, integrated in physical time
in the Serrin criterion. A finite lifetime is tested strictly from below. -/
def serrinDensity {d : ℕ} (v : Field d) : ℝ≥0∞ :=
  (eLpNorm v ((2 * d : ℕ) : ℝ≥0∞) volume) ^ 4

theorem peak_lt_top_iff_before {d : ℕ} {u : Velocity d} {τ : ℝ≥0∞}
    (smooth : CompactWindowBounds (fun t => charge (u t)) τ)
    (barrier : ChargeEscapes (fun t => charge (u t)) τ) (H : ℝ) (hH : 0 ≤ H) :
    peak u τ H < ⊤ ↔ ENNReal.ofReal H < τ :=
  profile_peak_lt_top_iff_before smooth barrier H hH

theorem all_windows_iff_global {d : ℕ} {u : Velocity d} {τ : ℝ≥0∞}
    (smooth : CompactWindowBounds (fun t => charge (u t)) τ)
    (barrier : ChargeEscapes (fun t => charge (u t)) τ) :
    (∀ H : ℝ, 0 < H → peak u τ H < ⊤) ↔ τ = ⊤ :=
  all_profile_windows_iff_global smooth barrier

/-- In positive dimension d=n+1, the pointwise Sobolev estimate and
the finite-time Serrin alternative suffice for the closed-window criterion.
The constant C absorbs the fourth power of the Sobolev embedding constant. -/
theorem peak_lt_top_iff_before_of_serrin (n : ℕ) (u : Velocity (n + 1)) (τ : ℝ≥0∞)
    (smooth : CompactWindowBounds (fun t => charge (u t)) τ)
    {C : ℝ≥0∞} (hC : C < ⊤)
    (embed : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ →
      serrinDensity (u t) ≤ C * (charge (u t)) ^ 2)
    (singular : τ < ⊤ → (∫⁻ t in Ico 0 τ.toReal, serrinDensity (u t)) = ⊤)
    (H : ℝ) (hH : 0 ≤ H) :
    peak u τ H < ⊤ ↔ ENNReal.ofReal H < τ :=
  peak_lt_top_iff_before smooth (barrier_of_serrin hC embed singular) H hH

end
end ModifiedNSE.Physical
