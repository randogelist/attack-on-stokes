import GGHResidualPhysical.Spine.Comparison

noncomputable section
namespace GGHResidualPhysical
open GGHResidualCH GGHResidualCH.Window Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

variable {S H W Z : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

namespace Scale
variable {X : Scale S H W Z} {a : S} {n : ℕ} {t s : ℝ}
  {i j : Option (ℝ → Z)} {v w : Trace H}

theorem Forms.peak_bound (F : Forms X) (hv : X.Lift a n t none v) :
    v.peak ≤ Real.exp (X.base a + F.C * X.action v) := by
  let f (x : ℝ) := F.C * (X.ν^3)⁻¹ * X.chart.critical v x ^ 4
  have hf : Continuous f := continuous_const.mul ((X.contCrit v).pow 4)
  have hn (x : ℝ) : 0 ≤ f x := by
    have hc := F.Cpos
    have hp := X.positive
    unfold f
    positivity
  have hu := F.single t v hv.2.2.1.2
  have hineq (x : ℝ) (hx : x ∈ Icc 0 t) :
      v.Y x ≤ v.Y 0 + ∫ y in (0:ℝ)..x, f y * v.Y y := by
    apply hu.le hx ((hf.mul v.contY).intervalIntegrable _ _)
    have hm : volume.restrict (Ioc 0 x) ≤ volume.restrict (Ioc 0 t) :=
      Measure.restrict_mono (Ioc_subset_Ioc le_rfl hx.2) le_rfl
    filter_upwards [ae_mono hm hv.2.2.2.2] with y hy
    exact F.point_single (u := X.chart.high v y) (p := v.u y) hy.1 hy.2
  have hact : (∫ x in (0:ℝ)..v.b, f x) = F.C * X.action v := by
    unfold f action Chart.cost
    rw [intervalIntegral.integral_const_mul, mul_assoc]
  have hbase : v.Y 0 ≤ Real.exp (X.base a) := by
    unfold Trace.Y base
    rw [hv.initial, Real.exp_log (by positivity)]
    linarith
  apply Trace.top_le v.pos.le
  intro b hb
  have he := integral_gronwall hf v.contY hn hb.1
    (fun x hx => hineq x ⟨hx.1, hx.2.trans (hb.2.trans hv.tag.le)⟩)
  rw [Real.exp_add]
  exact he.trans (mul_le_mul hbase (Real.exp_le_exp.mpr
    ((prefix_mono hf hn hb.1 hb.2).trans_eq hact)) (Real.exp_pos _).le (Real.exp_pos _).le)

end Scale
end GGHResidualPhysical
end
