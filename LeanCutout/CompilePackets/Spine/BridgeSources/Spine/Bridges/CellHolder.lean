
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.MeanInequalities

namespace AttackOnStokes.Bridges.CellHolder

open MeasureTheory Set
open scoped ENNReal Interval

noncomputable section

private theorem fourth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u : Ω → ℝ}
    (hu : Measurable u) (hi : Integrable (fun x => u x^4) μ) :
    MemLp (fun x => u x^2) 2 μ := by
  apply (memLp_two_iff_integrable_sq (hu.pow_const 2).aestronglyMeasurable).mpr
  simpa only [← pow_mul] using hi

/-- On each physical cell, time Hölder bounds the squared response
energy by the local fourth-power action of one trajectory and the
global fourth-power action of the other. -/
theorem localEnergy {V : Type*} [NormedAddCommGroup V] {T a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    {C : ℝ} (hC : 0 ≤ C) (f : ℝ → V) (hf : MemLp f 2 (volume.restrict (Icc 0 T)))
    (u v : ℝ → ℝ) (hu : Measurable u) (hv : Measurable v)
    (iu : IntegrableOn (fun x => u x^4) (Icc 0 T)) (iv : IntegrableOn (fun x => v x^4) (Icc 0 T))
    (estimate : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖f t‖ ≤ C*u t*v t) :
    (∫ t in Ioc a b, ‖f t‖^2) ≤ C^2 * (∫ t in Ioc a b, u t^4)^(1/2:ℝ) * (∫ t in Icc 0 T, v t^4)^(1/2:ℝ) := by
  let μ := volume.restrict (Ioc a b)
  have incl : Ioc a b ⊆ Icc 0 T := fun _ h => ⟨ha.trans h.1.le,h.2.trans hb⟩
  have leμ := volume.restrict_mono_set incl
  have iu' := iu.mono_set incl
  have iv' := iv.mono_set incl
  have hu' := fourth hu iu'
  have hv' := fourth hv iv'
  have HH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (.of_forall fun t => sq_nonneg (u t)) (.of_forall fun t => sq_nonneg (v t))
    (by simpa using hu') (by simpa using hv')
  have HH' : (∫ t, u t^2*v t^2 ∂μ) ≤ (∫ t, u t^4 ∂μ)^(1/2:ℝ)*(∫ t, v t^4 ∂μ)^(1/2:ℝ) := by
    simpa only [Real.rpow_two,← pow_mul] using HH
  have upper : (∫ t, v t^4 ∂μ) ≤ ∫ t in Icc 0 T, v t^4 :=
    integral_mono_measure leμ (.of_forall fun _ => by positivity) iv
  calc
    _ ≤ ∫ t, C^2*(u t^2*v t^2) ∂μ := by
      apply integral_mono_ae (((hf.mono_measure leμ).integrable_norm_pow (p:=2) (by decide)))
        ((hu'.integrable_mul hv').const_mul _)
      filter_upwards [estimate.filter_mono (ae_mono leμ)] with t h
      simpa only [Pi.mul_apply,mul_pow,mul_assoc] using pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = C^2 * ∫ t, u t^2*v t^2 ∂μ := integral_const_mul _ _
    _ ≤ C^2*((∫ t, u t^4 ∂μ)^(1/2:ℝ)*(∫ t, v t^4 ∂μ)^(1/2:ℝ)) := mul_le_mul_of_nonneg_left HH' (sq_nonneg _)
    _ ≤ _ := by rw [← mul_assoc]; gcongr

#print axioms localEnergy
end
end AttackOnStokes.Bridges.CellHolder
