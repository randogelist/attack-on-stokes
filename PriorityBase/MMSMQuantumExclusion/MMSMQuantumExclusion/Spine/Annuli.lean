import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field

/-!
# BX44. Annular observations under a fixed probability law

The deterministic bound on regular data may depend on the datum.
Only the clipped observable uses an integrable majorant.
-/

open Filter MeasureTheory
open scoped Topology

namespace MMSMQuantumExclusion

set_option autoImplicit false

variable {D : Type*} [MeasurableSpace D] {μ : Measure D} [IsProbabilityMeasure μ]
  {S : Set D} {H : ℕ → D → ℝ} {t : ℕ → ℝ}

private theorem bounded_ratio_zero {u : ℕ → ℝ}
    (h0 : ∀ n, 0 ≤ u n) (hB : ∃ C : ℝ, ∀ n, u n ≤ C)
    (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => u n / t n) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hB
  exact tendsto_bdd_div_atTop_nhds_zero (f := u) (b := 0) (B := C)
    (Eventually.of_forall h0) (Eventually.of_forall hC) ht

private theorem bounded_clipped_zero {u : ℕ → ℝ}
    (h0 : ∀ n, 0 ≤ u n) (hB : ∃ C : ℝ, ∀ n, u n ≤ C)
    (ht0 : ∀ n, 0 ≤ t n) (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => min 1 (u n / t n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (bounded_ratio_zero h0 hB ht) ?_ ?_
  · intro n
    exact le_min zero_le_one (div_nonneg (h0 n) (ht0 n))
  · intro n
    exact min_le_right _ _

private theorem clipped_integral_limit (f : D → ℝ)
    (hH : ∀ n, Measurable (H n)) (h0 : ∀ n a, 0 ≤ H n a)
    (ht0 : ∀ n, 0 ≤ t n)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun n => min 1 (H n a / t n)) atTop (𝓝 (f a))) :
    Tendsto (fun n => ∫ a, min 1 (H n a / t n) ∂μ) atTop (𝓝 (∫ a, f a ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence
    (F := fun n a => min 1 (H n a / t n)) (f := f)
    (fun _ => (1 : ℝ)) ?_ (integrable_const _) ?_ hlim
  · intro n
    apply Measurable.aestronglyMeasurable
    simp only [div_eq_mul_inv]
    exact measurable_const.min ((hH n).mul_const (t n)⁻¹)
  · intro n
    refine Eventually.of_forall fun a => ?_
    have h : 0 ≤ min 1 (H n a / t n) :=
      le_min zero_le_one (div_nonneg (h0 n a) (ht0 n))
    rw [Real.norm_eq_abs, abs_of_nonneg h]
    exact min_le_left _ _

/-- Equation (101). No moment assumption is made on the random bound. -/
theorem annuli_bx44 (hD : μ (Sᶜ) = 0)
    (hH : ∀ n, Measurable (H n)) (h0 : ∀ n a, 0 ≤ H n a)
    (hB : ∀ a ∈ S, ∃ C : ℝ, ∀ n, H n a ≤ C) :
    (∀ᵐ a ∂μ, ∃ C : ℝ, ∀ n, H n a ≤ C) ∧
    (∀ᵐ a ∂μ, Tendsto (fun n : ℕ => H n a / (n : ℝ)) atTop (𝓝 0)) ∧
    ∀ t : ℕ → ℝ, (∀ n, 0 ≤ t n) → Tendsto t atTop atTop →
      Tendsto (fun n => ∫ a, min 1 (H n a / t n) ∂μ) atTop (𝓝 0) := by
  have hS : ∀ᵐ a ∂μ, a ∈ S := ae_iff.mpr hD
  have hb : ∀ᵐ a ∂μ, ∃ C : ℝ, ∀ n, H n a ≤ C := hS.mono hB
  refine ⟨hb, ?_, ?_⟩
  · refine hb.mono fun a ha => ?_
    exact bounded_ratio_zero (u := fun n => H n a) (t := fun n : ℕ => (n : ℝ))
      (fun n => h0 n a) ha tendsto_natCast_atTop_atTop
  · intro t ht0 ht
    have hl : ∀ᵐ a ∂μ, Tendsto (fun n => min 1 (H n a / t n)) atTop (𝓝 0) := by
      refine hb.mono fun a ha => ?_
      exact bounded_clipped_zero (u := fun n => H n a) (fun n => h0 n a) ha ht0 ht
    simpa only [integral_zero] using
      (clipped_integral_limit (μ := μ) (fun _ => 0) hH h0 ht0 hl)

/-- Arbitrary initial values of a divergent normalizer do not affect (101). -/
theorem annuli_any_normalizer (hD : μ (Sᶜ) = 0)
    (hH : ∀ n, Measurable (H n)) (h0 : ∀ n a, 0 ≤ H n a)
    (hB : ∀ a ∈ S, ∃ C : ℝ, ∀ n, H n a ≤ C)
    (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => ∫ a, min 1 (H n a / t n) ∂μ) atTop (𝓝 0) := by
  let v : ℕ → ℝ := fun n => max 0 (t n)
  have hv : v =ᶠ[atTop] t :=
    (ht.eventually (eventually_ge_atTop (0 : ℝ))).mono fun _ hn => max_eq_right hn
  have hlim : Tendsto v atTop atTop := ht.congr' hv.symm
  have hz := (annuli_bx44 hD hH h0 hB).2.2 v (fun _ => le_max_left _ _) hlim
  refine hz.congr' ?_
  exact Eventually.mono hv fun n hn =>
    congrArg (fun z : ℝ => ∫ a, min 1 (H n a / z) ∂μ) hn

/-- Equation (94). The lower threshold is stated using all strict lower
bounds, so equality of the limiting ratio to one is allowed. -/
theorem annuli_failure_mass (μ : Measure D) [IsProbabilityMeasure μ]
    (hS : MeasurableSet S) (hH : ∀ n, Measurable (H n)) (h0 : ∀ n a, 0 ≤ H n a)
    (hB : ∀ a ∈ S, ∃ C : ℝ, ∀ n, H n a ≤ C)
    (ht0 : ∀ n, 0 ≤ t n) (ht : Tendsto t atTop atTop)
    (hfail : ∀ a ∉ S, ∀ c : ℝ, c < 1 → ∀ᶠ n in atTop, c < H n a / t n) :
    Tendsto (fun n => ∫ a, min 1 (H n a / t n) ∂μ) atTop (𝓝 (μ.real (Sᶜ))) := by
  rw [← integral_indicator_one hS.compl]
  apply clipped_integral_limit _ hH h0 ht0
  refine Eventually.of_forall fun a => ?_
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_notMem (show a ∉ Sᶜ from fun h => h ha)]
    exact bounded_clipped_zero (u := fun n => H n a) (fun n => h0 n a) (hB a ha) ht0 ht
  · rw [Set.indicator_of_mem (show a ∈ Sᶜ from ha)]
    change Tendsto (fun n => min 1 (H n a / t n)) atTop (𝓝 (1 : ℝ))
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro c hc
      exact (hfail a ha c hc).mono fun _ hn => lt_min_iff.mpr ⟨hc, hn⟩
    · intro c hc
      exact Eventually.of_forall fun _ => lt_of_le_of_lt (min_le_left _ _) hc

/-- With the two deterministic alternatives in (92), vanishing of the
clipped mean is equivalent to zero failure mass. -/
theorem annuli_zero_iff (hS : MeasurableSet S)
    (hH : ∀ n, Measurable (H n)) (h0 : ∀ n a, 0 ≤ H n a)
    (hB : ∀ a ∈ S, ∃ C : ℝ, ∀ n, H n a ≤ C)
    (ht0 : ∀ n, 0 ≤ t n) (ht : Tendsto t atTop atTop)
    (hfail : ∀ a ∉ S, ∀ c : ℝ, c < 1 → ∀ᶠ n in atTop, c < H n a / t n) :
    μ (Sᶜ) = 0 ↔
      Tendsto (fun n => ∫ a, min 1 (H n a / t n) ∂μ) atTop (𝓝 0) := by
  constructor
  · intro hD
    exact (annuli_bx44 hD hH h0 hB).2.2 t ht0 ht
  · intro hz
    have hlim := annuli_failure_mass μ hS hH h0 hB ht0 ht hfail
    exact (measureReal_eq_zero_iff (measure_ne_top μ (Sᶜ))).mp (tendsto_nhds_unique hlim hz)

end MMSMQuantumExclusion
