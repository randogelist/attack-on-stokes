import ModifiedNSE.WindowComparison
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Integrals of squared Fourier charges on finite time windows. A finite
maximal time is detected by divergence of the true integral at that time.
Fatou transfers this divergence even from pointwise preterminal approximation. -/

set_option autoImplicit false

namespace ModifiedNSE.Integrated
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

def budget (q : ℕ → ℝ → ℝ≥0∞) (H : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) H, (q N t) ^ 2

def budgetLimit (q : ℕ → ℝ → ℝ≥0∞) (H : ℝ) : ℝ≥0∞ :=
  atTop.liminf (budget q H)

/-- The physical continuation input can be supplied by the Sobolev embedding
and the finite-lifetime Serrin criterion, with no Fourier approximation input. -/
theorem terminal_of_serrin {a ρ : ℝ → ℝ≥0∞} {τ C : ℝ≥0∞} (hC : C < ⊤)
    (embed : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ρ t ≤ C * (a t) ^ 2)
    (singular : τ < ⊤ → (∫⁻ t in Ico 0 τ.toReal, ρ t) = ⊤) :
    τ < ⊤ → (∫⁻ t in Ico 0 τ.toReal, (a t) ^ 2) = ⊤ := by
  intro hτ
  by_contra hne
  have hle : (∫⁻ t in Ico 0 τ.toReal, ρ t) ≤
      ∫⁻ t in Ico 0 τ.toReal, C * (a t) ^ 2 :=
    setLIntegral_mono' measurableSet_Ico (fun t ht => embed t ht.1
      ((ENNReal.ofReal_lt_iff_lt_toReal ht.1 hτ.ne).mpr ht.2))
  rw [lintegral_const_mul' C _ hC.ne] at hle
  exact (hle.trans_lt (ENNReal.mul_lt_top hC (lt_top_iff_ne_top.mpr hne))).ne (singular hτ)

private theorem square_shift_bound (x : ℝ≥0∞) :
    (x + 1) ^ 2 ≤ 4 * x ^ 2 + 4 := by
  by_cases hx : x ≤ 1
  · calc
      (x + 1) ^ 2 ≤ ((1 : ℝ≥0∞) + 1) ^ 2 :=
        pow_le_pow_left' (add_le_add hx le_rfl) 2
      _ = 0 + 4 := by norm_num
      _ ≤ 4 * x ^ 2 + 4 := add_le_add bot_le le_rfl
  · calc
      (x + 1) ^ 2 ≤ (x + x) ^ 2 :=
        pow_le_pow_left' (add_le_add le_rfl (le_of_not_ge hx)) 2
      _ = 4 * x ^ 2 + 0 := by ring
      _ ≤ 4 * x ^ 2 + 4 := add_le_add le_rfl bot_le

variable {q : ℕ → ℝ → ℝ≥0∞} {a : ℝ → ℝ≥0∞} {τ : ℝ≥0∞}

/-- One direction needs only eventual boundedness on strictly preterminal
windows. The other uses the square-integral divergence and a one-sided
pointwise error of at most one. The cutoff profiles are required to be a.e.
measurable only where Fatou is applied. -/
theorem budgetLimit_lt_top_iff_before_of_bounds
    (upper : ∀ H : ℝ, 0 ≤ H → ENNReal.ofReal H < τ →
      ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ N : ℕ in atTop,
        ∀ t ∈ Icc (0 : ℝ) H, q N t ≤ B)
    (lower : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ →
      ∀ᶠ N : ℕ in atTop, a t ≤ q N t + 1)
    (hmeas : ∀ N : ℕ, AEMeasurable (fun t => (q N t) ^ 2)
      (volume.restrict (Ico (0 : ℝ) τ.toReal)))
    (terminal : τ < ⊤ → (∫⁻ t in Ico 0 τ.toReal, (a t) ^ 2) = ⊤)
    (H : ℝ) (hH : 0 ≤ H) :
    budgetLimit q H < ⊤ ↔ ENNReal.ofReal H < τ := by
  constructor
  · intro hlim
    by_contra hlate
    have hτH : τ ≤ ENNReal.ofReal H := le_of_not_gt hlate
    have hτ : τ < ⊤ := hτH.trans_lt ENNReal.ofReal_lt_top
    let s := Ico (0 : ℝ) τ.toReal
    have hsub : s ⊆ Icc 0 H :=
      fun _ ht => ⟨ht.1, ht.2.le.trans (ENNReal.toReal_le_of_le_ofReal hH hτH)⟩
    let f : ℕ → ℝ → ℝ≥0∞ := fun N t => 4 * (q N t) ^ 2 + 4
    have hfatou := lintegral_liminf_le' (μ := volume.restrict s)
      (u := (atTop : Filter ℕ)) (f := f)
      (fun N => ((hmeas N).const_mul 4).add_const 4)
    have hpoint : (∫⁻ t in s, (a t) ^ 2) ≤
        ∫⁻ t in s, atTop.liminf (fun N => f N t) := by
      apply setLIntegral_mono' measurableSet_Ico
      intro t ht
      apply le_liminf_of_le (by isBoundedDefault)
      have htτ := (ENNReal.ofReal_lt_iff_lt_toReal ht.1 hτ.ne).mpr ht.2
      filter_upwards [lower t ht.1 htτ] with N hn
      exact (pow_le_pow_left' hn 2).trans (square_shift_bound (q N t))
    obtain ⟨B, hB, hBfinite⟩ := exists_between hlim
    have hsmall : ∃ᶠ N : ℕ in atTop, budget q H N < B :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hB
    have hmajor : ∃ᶠ N : ℕ in atTop, (∫⁻ t in s, f N t) ≤ 4 * B + 4 * volume s := by
      apply hsmall.mono
      intro N hN
      have hshort : (∫⁻ t in s, (q N t) ^ 2) ≤ B :=
        (lintegral_mono_set hsub).trans hN.le
      change (∫⁻ t in s, 4 * (q N t) ^ 2 + 4) ≤ _
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul'' _ (hmeas N),
        setLIntegral_const]
      exact add_le_add (mul_le_mul' le_rfl hshort) le_rfl
    have hvol : volume s < ⊤ := measure_Ico_lt_top
    have hfinite : (4 : ℝ≥0∞) * B + 4 * volume s < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hBfinite,
        ENNReal.mul_lt_top (by norm_num) hvol⟩
    exact ((hpoint.trans (hfatou.trans (liminf_le_of_frequently_le' hmajor))).trans_lt hfinite).ne
      (terminal hτ)
  · intro hbefore
    obtain ⟨B, hB, hupper⟩ := upper H hH hbefore
    have hu : ∀ᶠ N : ℕ in atTop, budget q H N ≤ B ^ 2 * volume (Icc (0 : ℝ) H) := by
      filter_upwards [hupper] with N hN
      calc
        budget q H N ≤ ∫⁻ _t in Icc (0 : ℝ) H, B ^ 2 :=
          setLIntegral_mono measurable_const (fun t ht => pow_le_pow_left' (hN t ht) 2)
        _ = _ := setLIntegral_const _ _
    exact (liminf_le_of_frequently_le' hu.frequently).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top hB) measure_Icc_lt_top)

theorem budgetLimit_lt_top_iff_before (w : WindowComparison.Inputs q a τ)
    (hmeas : ∀ N : ℕ, AEMeasurable (fun t => (q N t) ^ 2)
      (volume.restrict (Ico (0 : ℝ) τ.toReal)))
    (terminal : τ < ⊤ → (∫⁻ t in Ico 0 τ.toReal, (a t) ^ 2) = ⊤)
    (H : ℝ) (hH : 0 ≤ H) :
    budgetLimit q H < ⊤ ↔ ENNReal.ofReal H < τ := by
  refine budgetLimit_lt_top_iff_before_of_bounds ?_ w.lower hmeas terminal H hH
  intro J hJ hbefore
  obtain ⟨B, hB, hbound⟩ := w.compact J hJ hbefore
  refine ⟨B + 1, ENNReal.add_lt_top.mpr ⟨hB, by norm_num⟩, ?_⟩
  filter_upwards [w.upper J hJ hbefore] with N hN
  exact fun t ht => (hN t ht).trans (add_le_add (hbound t ht) le_rfl)

/-- The exact endpoint H = τ.toReal is on the divergent side. -/
theorem budgetLimit_eq_top_iff_lifetime_le (w : WindowComparison.Inputs q a τ)
    (hmeas : ∀ N : ℕ, AEMeasurable (fun t => (q N t) ^ 2)
      (volume.restrict (Ico (0 : ℝ) τ.toReal)))
    (terminal : τ < ⊤ → (∫⁻ t in Ico 0 τ.toReal, (a t) ^ 2) = ⊤)
    (H : ℝ) (hH : 0 ≤ H) :
    budgetLimit q H = ⊤ ↔ τ ≤ ENNReal.ofReal H := by
  have hw := budgetLimit_lt_top_iff_before w hmeas terminal H hH
  constructor
  · intro h
    exact le_of_not_gt (fun hb => (hw.mpr hb).ne h)
  · intro h
    by_contra hne
    exact (not_lt_of_ge h) (hw.mp (lt_top_iff_ne_top.mpr hne))

theorem finite_iff_global (w : WindowComparison.Inputs q a τ)
    (hmeas : ∀ N : ℕ, AEMeasurable (fun t => (q N t) ^ 2)
      (volume.restrict (Ico (0 : ℝ) τ.toReal)))
    (terminal : τ < ⊤ → (∫⁻ t in Ico 0 τ.toReal, (a t) ^ 2) = ⊤) :
    (∀ n : ℕ, budgetLimit q ((n : ℝ) + 1) < ⊤) ↔ τ = ⊤ := by
  have each (n : ℕ) : budgetLimit q ((n : ℝ) + 1) < ⊤ ↔
      WindowComparison.peakLimit q ((n : ℝ) + 1) < ⊤ :=
    (budgetLimit_lt_top_iff_before w hmeas terminal ((n : ℝ) + 1) (by positivity)).trans
      (WindowComparison.peak_lt_top_iff_before w ((n : ℝ) + 1) (by positivity)).symm
  exact ⟨fun h => (WindowComparison.finite_iff_global w).mp (fun n => (each n).mp (h n)),
    fun h n => (each n).mpr ((WindowComparison.finite_iff_global w).mpr h n)⟩

end
end ModifiedNSE.Integrated
