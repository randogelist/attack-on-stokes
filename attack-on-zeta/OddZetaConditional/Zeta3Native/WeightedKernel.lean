import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Native weighted kernel moments

The measure-only moment argument used by the project's HVR normalization also
works before normalization and on an arbitrary measure space. An integrable
nonnegative weight and a measurable kernel in `[0, ρ]` give integrable moments
bounded by `ρ ^ n` times the weight's mass. Strict positivity of both factors
almost everywhere gives strictly positive moments on a space of positive mass.

These are proved integral inequalities. The proof imports and uses no
resolvent, AHVR, or other project axiom.
-/

noncomputable section

open MeasureTheory

namespace Zeta3Native.WeightedKernel

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {q w : α → ℝ} {ρ : ℝ}

/-- A measurable bounded multiplier preserves integrability of an arbitrary weight. -/
theorem integrable_mul_of_ae_norm_le {f : α → ℝ} {C : ℝ}
    (hfm : AEMeasurable f μ) (hwi : Integrable w μ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    Integrable (fun x => f x * w x) μ := by
  apply (hwi.norm.const_mul C).mono'
    (hfm.mul hwi.aemeasurable).aestronglyMeasurable
  exact hbound.mono fun x hx => by
    change ‖f x * w x‖ ≤ C * ‖w x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem pow_mul_nonneg_ae (n : ℕ)
    (hq : ∀ᵐ x ∂μ, 0 ≤ q x) (hw : ∀ᵐ x ∂μ, 0 ≤ w x) :
    ∀ᵐ x ∂μ, 0 ≤ q x ^ n * w x :=
  (hq.and hw).mono fun _ hx => mul_nonneg (pow_nonneg hx.1 n) hx.2

theorem pow_mul_le_ae (n : ℕ)
    (hq : ∀ᵐ x ∂μ, 0 ≤ q x) (hρ : ∀ᵐ x ∂μ, q x ≤ ρ)
    (hw : ∀ᵐ x ∂μ, 0 ≤ w x) :
    ∀ᵐ x ∂μ, q x ^ n * w x ≤ ρ ^ n * w x :=
  ((hq.and hρ).and hw).mono fun _ hx =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1.1 hx.1.2 n) hx.2

/-- Domination by the base weight proves integrability of every moment. -/
theorem integrable_pow_mul (n : ℕ)
    (hqm : AEMeasurable q μ) (hwi : Integrable w μ)
    (hq : ∀ᵐ x ∂μ, 0 ≤ q x) (hρ : ∀ᵐ x ∂μ, q x ≤ ρ)
    (hw : ∀ᵐ x ∂μ, 0 ≤ w x) :
    Integrable (fun x => q x ^ n * w x) μ := by
  apply (hwi.const_mul (ρ ^ n)).mono_nonneg
    ((hqm.pow_const n).mul hwi.aemeasurable).aestronglyMeasurable
  · exact pow_mul_nonneg_ae n hq hw
  · exact pow_mul_le_ae n hq hρ hw

/-- The mass bound is geometric in the moment order. -/
theorem integral_pow_mul_le (n : ℕ)
    (hqm : AEMeasurable q μ) (hwi : Integrable w μ)
    (hq : ∀ᵐ x ∂μ, 0 ≤ q x) (hρ : ∀ᵐ x ∂μ, q x ≤ ρ)
    (hw : ∀ᵐ x ∂μ, 0 ≤ w x) :
    (∫ x, q x ^ n * w x ∂μ) ≤ ρ ^ n * ∫ x, w x ∂μ := by
  calc
    (∫ x, q x ^ n * w x ∂μ) ≤ ∫ x, ρ ^ n * w x ∂μ :=
      integral_mono_ae (integrable_pow_mul n hqm hwi hq hρ hw)
        (hwi.const_mul (ρ ^ n)) (pow_mul_le_ae n hq hρ hw)
    _ = ρ ^ n * ∫ x, w x ∂μ := integral_const_mul _ _

/-- Strictly positive kernels and weights give strictly positive moments. -/
theorem integral_pow_mul_pos (n : ℕ)
    (hi : Integrable (fun x => q x ^ n * w x) μ)
    (hq : ∀ᵐ x ∂μ, 0 < q x) (hw : ∀ᵐ x ∂μ, 0 < w x)
    (hμ : 0 < μ Set.univ) :
    0 < ∫ x, q x ^ n * w x ∂μ := by
  have hp : ∀ᵐ x ∂μ, 0 < q x ^ n * w x :=
    (hq.and hw).mono fun _ hx => mul_pos (pow_pos hx.1 n) hx.2
  rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ hx => hx.le) hi]
  have hs : μ (Function.support (fun x => q x ^ n * w x)) = μ Set.univ := by
    apply measure_congr
    exact hp.mono fun x hx => by
      change (q x ^ n * w x ≠ 0) = True
      exact propext ⟨fun _ => trivial, fun _ => ne_of_gt hx⟩
  rw [hs]
  exact hμ

end Zeta3Native.WeightedKernel
