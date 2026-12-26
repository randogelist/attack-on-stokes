import Spine.SunColumns
import Spine.SunRowL2
import Spine.SunSlopeL2
import Spine.SunOddPotentialL2
import Spine.SunAbelLimit

/-! Regularity is a consequence of the logarithmic equation.
The source is integrable on each of the two arcs. The two endpoint
atoms contribute individual columns of the same kernel. -/

namespace SteklovOdd

open Set Filter MeasureTheory

theorem SunArcEquations.slope_memLp {d a τ k : ℝ} {u z : ℝ → ℝ}
    (he : SunArcEquations d a τ k u z) :
    MemLp z 2 (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
  obtain ⟨M, hM⟩ := sunD_columns
  have hm : Measurable (fun p : ℝ × ℝ => sunD p.1 p.2) := by
    unfold sunD
    fun_prop
  have hcol (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) Real.pi) :=
    And.intro (hM y hy).1.integrable_sq (hM y hy).2
  have h₁ : a ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨he.order.trans_lt he.width, by linarith only [he.width, he.separated]⟩
  have h₂ : sunR d a ∈ Ioo (0 : ℝ) Real.pi := by
    unfold sunR
    constructor <;> linarith only [he.order, he.width, he.separated]
  have hleft := sun_row_L2 (K := sunD) hm hcol (Ioo_subset_Ioo le_rfl h₁.2.le)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le h₁.1.le).mp (he.integrable 0 a))
  have hright := sun_row_L2 (K := sunD) hm hcol (Ioo_subset_Ioo h₂.1.le le_rfl)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le h₂.2.le).mp (he.integrable _ _))
  have hends := ((hM a h₁).1.add (hM _ h₂).1).const_mul τ
  refine (((hleft.add hright).add hends).const_mul k⁻¹).ae_eq ?_
  filter_upwards [he.equation] with x hx
  have h := hx.2
  rw [intervalIntegral.integral_of_le h₁.1.le, intervalIntegral.integral_of_le h₂.2.le,
    ← restrict_Ioo_eq_restrict_Ioc, ← restrict_Ioo_eq_restrict_Ioc] at h
  exact (congrArg (k⁻¹ * ·) h.symm).trans (inv_mul_cancel_left₀ he.scale.ne' _)

theorem SunArcEquations.odd_integrals {d a τ k : ℝ} {u z : ℝ → ℝ}
    (he : SunArcEquations d a τ k u z) :
    SunOddIntegrable d a (sunNeg (sunSlopeDiff d z)) ∧
    SunSineExhaustion d a (sunNeg (sunSlopeDiff d z)) := by
  have hπ : a < Real.pi := by linarith only [he.width, he.separated]
  have hi := sun_odd_integrable he.order he.width.le hπ
    (sun_slope_L2 he hπ.le he.slope_memLp)
  exact ⟨hi, sun_sine_exhaustion he.order he.width.le hπ.le (fun _ => le_max_right _ _) hi⟩

#print axioms SunArcEquations.slope_memLp
#print axioms SunArcEquations.odd_integrals

end SteklovOdd
