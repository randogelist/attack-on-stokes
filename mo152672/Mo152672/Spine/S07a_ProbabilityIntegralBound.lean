import Mo152672.Spine.S07_StrongApproxIdentity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Compact finite-p integral average donor. Normalize the mollifier
to a probability measure. The estimate uses monotonicity of Lp norms
on probability spaces, then Tonelli; p=1 is included directly.
This file does not depend on B2bC or B2bD. -/
namespace OMA.S_mo_152672.Spine

open MeasureTheory Set Filter
open scoped ENNReal

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
variable {μ : Measure X} {ν : Measure T}

theorem mo_probability_average_enorm_le [IsProbabilityMeasure ν]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : T → ℝ}
    (hf : AEStronglyMeasurable f ν) :
    ‖∫ t, f t ∂ν‖ₑ ≤ eLpNorm f p ν := by
  calc
    _ ≤ ∫⁻ t, ‖f t‖ₑ ∂ν := enorm_integral_le_lintegral_enorm f
    _ = eLpNorm f 1 ν := eLpNorm_one_eq_lintegral_enorm.symm
    _ ≤ eLpNorm f p ν := eLpNorm_le_eLpNorm_of_exponent_le hp hf

private theorem mo_eLpNorm_rpow_eq {A : Type*} [MeasurableSpace A]
    (η : Measure A) (f : A → ℝ) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hpt : p ≠ ∞) :
    (eLpNorm f p η) ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂η := by
  rw [eLpNorm_eq_eLpNorm' hp0 hpt]
  exact (lintegral_rpow_enorm_eq_rpow_eLpNorm'
    (ENNReal.toReal_pos hp0 hpt)).symm

/-- Raw jointly measurable representatives suffice. No point evaluation
of a Bochner integral in the quotient Lp space is used. -/
theorem mo_probability_average_product_rpow
    [SFinite μ] [IsProbabilityMeasure ν] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (F : X → T → ℝ) (hF : Measurable (Function.uncurry F)) :
    (eLpNorm (fun x => ∫ t, F x t ∂ν) p μ)^p.toReal ≤
      ∫⁻ t, (eLpNorm (fun x => F x t) p μ)^p.toReal ∂ν := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hpoint (x : X) :
      ‖∫ t, F x t ∂ν‖ₑ ≤ eLpNorm (F x) p ν := by
    apply mo_probability_average_enorm_le hp
    have hs : Measurable (F x) :=
      hF.comp (measurable_const.prodMk measurable_id)
    exact hs.aestronglyMeasurable
  have hMeas : AEMeasurable
      (Function.uncurry (fun x t => ‖F x t‖ₑ ^ p.toReal)) (μ.prod ν) :=
    ((ENNReal.continuous_rpow_const (y := p.toReal)).measurable.comp
      hF.enorm).aemeasurable
  rw [mo_eLpNorm_rpow_eq μ _ hp0 hpt]
  calc
    _ ≤ ∫⁻ x, (eLpNorm (F x) p ν)^p.toReal ∂μ :=
      lintegral_mono (fun x => ENNReal.rpow_le_rpow (hpoint x) hpos.le)
    _ = ∫⁻ x, ∫⁻ t, ‖F x t‖ₑ ^ p.toReal ∂ν ∂μ := by
      simp_rw [mo_eLpNorm_rpow_eq ν _ hp0 hpt]
    _ = ∫⁻ t, ∫⁻ x, ‖F x t‖ₑ ^ p.toReal ∂μ ∂ν :=
      lintegral_lintegral_swap hMeas
    _ = _ := by simp_rw [mo_eLpNorm_rpow_eq μ _ hp0 hpt]

/-- Uniform a.e. fiber control yields strong finite-p control of the
average. The bound is valid for real-valued Lp seminorm data even before
proving MemLp of the average. -/
theorem mo_probability_average_eLpNorm_le
    [SFinite μ] [IsProbabilityMeasure ν] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (F : X → T → ℝ) (hF : Measurable (Function.uncurry F))
    (ε : ℝ≥0∞)
    (hε : ∀ᵐ t ∂ν, eLpNorm (fun x => F x t) p μ ≤ ε) :
    eLpNorm (fun x => ∫ t, F x t ∂ν) p μ ≤ ε := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  apply (ENNReal.rpow_le_rpow_iff hpos).mp
  calc
    _ ≤ ∫⁻ t, (eLpNorm (fun x => F x t) p μ)^p.toReal ∂ν :=
      mo_probability_average_product_rpow hp hpt F hF
    _ ≤ ∫⁻ _ : T, ε^p.toReal ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hε] with t ht
      exact ENNReal.rpow_le_rpow ht hpos.le
    _ = _ := by simp

#print axioms mo_probability_average_enorm_le
#print axioms mo_probability_average_product_rpow
#print axioms mo_probability_average_eLpNorm_le
end OMA.S_mo_152672.Spine
