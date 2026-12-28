import GGHResidualPhysical.Spine.Prefix

/-!
# BX11. Quantitative continuity of the action and energy control

The full-lift statements use only the common endpoint. The bounds also
apply to any two traces of the same length.
-/
noncomputable section
namespace GGHResidualPhysical.Scale
open GGHResidualCH GGHResidualCH.Window Set MeasureTheory
set_option autoImplicit false

variable {S H W Z : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {X : Scale S H W Z} {a : S} {n : ℕ} {t : ℝ} {v w : Trace H}

private theorem fourth_diff {x y R d : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R)
    (hd : |x-y| ≤ d) : |x^4 - y^4| ≤ 4 * R^3 * d := by
  have hR := (abs_nonneg _).trans hx
  have hD := (abs_nonneg _).trans hd
  have hs : |x+y| ≤ 2*R := (abs_add_le x y).trans ((add_le_add hx hy).trans_eq (two_mul R).symm)
  have hxx : x^2 ≤ R^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hyy : y^2 ≤ R^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hq : |x^2 + y^2| ≤ 2*R^2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ x^2 + y^2), two_mul]
    exact add_le_add hxx hyy
  rw [show x^4 - y^4 = (x-y) * (x+y) * (x^2+y^2) by ring, abs_mul, abs_mul]
  calc
    _ ≤ d * (2*R) * (2*R^2) :=
      mul_le_mul (mul_le_mul hd hs (abs_nonneg _) hD) hq (abs_nonneg _) (by positivity)
    _ = _ := by ring

private theorem common_gap (hv : v.b = t) (hw : w.b = t) {x : ℝ} (hx : x ∈ Icc 0 t) :
    ‖w.u x - v.u x‖^2 ≤ v.err w :=
  v.gap_le w (x := x) (by rw [hv, hw, min_self]; exact hx)

theorem critical_fourth_diff (X : Scale S H W Z) (hv : v.b = t) (hw : w.b = t)
    (he : v.err w < 1) {x : ℝ} (hx : x ∈ Icc 0 t) :
    |X.chart.critical w x ^ 4 - X.chart.critical v x ^ 4| ≤
      4 * (1 + Real.sqrt v.peak)^3 * Real.sqrt (v.err w) := by
  have hvx : ‖v.u x‖ ≤ Real.sqrt v.peak :=
    Real.le_sqrt_of_sq_le (v.y_le (x := x) (by rw [hv]; exact hx))
  have hg := common_gap hv hw hx
  have hd : ‖w.u x - v.u x‖ ≤ Real.sqrt (v.err w) := Real.le_sqrt_of_sq_le hg
  have hone : Real.sqrt (v.err w) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt he.le
  apply fourth_diff
  · exact (X.χbound (w.u x)).trans ((norm_le_norm_sub_add (w.u x) (v.u x)).trans
      (add_le_add (hd.trans hone) hvx))
  · exact (X.χbound (v.u x)).trans (hvx.trans (le_add_of_nonneg_left zero_le_one))
  · exact (X.χdiff (w.u x) (v.u x)).trans hd

/-- The factor 4 comes from factoring the difference of the fourth powers. -/
theorem action_bound (X : Scale S H W Z) (hv : v.b = t) (hw : w.b = t)
    (he : v.err w < 1) :
    |X.action w - X.action v| ≤
      4 * (X.ν^3)⁻¹ * t * (1 + Real.sqrt v.peak)^3 * Real.sqrt (v.err w) := by
  have ht : 0 ≤ t := v.pos.le.trans_eq hv
  have hν : 0 ≤ (X.ν^3)⁻¹ := inv_nonneg.mpr (pow_nonneg X.positive.le 3)
  have hu : ‖∫ x in (0:ℝ)..t, X.chart.critical w x ^ 4 - X.chart.critical v x ^ 4‖ ≤
      4 * (1 + Real.sqrt v.peak)^3 * Real.sqrt (v.err w) * |t - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le ht]
    intro x hx
    rw [Real.norm_eq_abs]
    exact X.critical_fourth_diff hv hw he (Ioc_subset_Icc_self hx)
  have hi (u : Trace H) :
      IntervalIntegrable (fun x => X.chart.critical u x ^ 4) volume 0 t :=
    ((X.contCrit u).pow 4).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hi w) (hi v), Real.norm_eq_abs,
      sub_zero, abs_of_nonneg ht] at hu
  unfold action Chart.cost
  rw [hw, hv, ← mul_sub, abs_mul, abs_of_nonneg hν]
  exact (mul_le_mul_of_nonneg_left hu hν).trans_eq (by ring)

/-- BX11 with the explicit radius, uniform over the forced input. -/
theorem action_modulus (hv : X.Lift a n t none v) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r w, X.Lift a n t (some r) w → v.err w < ρ →
      |X.action w - X.action v| < ε := by
  let L := 4 * (X.ν^3)⁻¹ * t * (1 + Real.sqrt v.peak)^3
  have hL : 0 ≤ L := by
    have ht := hv.1
    have hν := X.positive
    unfold L
    positivity
  have hp : 0 < 1 + L := by positivity
  have hd : 0 < ε / (1 + L) := div_pos hε hp
  refine ⟨min 1 ((ε / (1 + L))^2), lt_min zero_lt_one (sq_pos_of_pos hd), ?_⟩
  intro r w hw he
  obtain ⟨he1, he2⟩ := lt_min_iff.mp he
  have hs := (Real.sqrt_lt' hd).mpr he2
  have hu := (lt_div_iff₀ hp).mp hs
  refine (X.action_bound hv.tag hw.tag he1).trans_lt ?_
  change L * Real.sqrt (v.err w) < ε
  calc
    _ ≤ (1 + L) * Real.sqrt (v.err w) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _)
    _ = Real.sqrt (v.err w) * (1 + L) := mul_comm _ _
    _ < ε := hu

/-- Energy comparison retaining the squared error, valid at any distance. -/
theorem energy_comparison (hv : v.b = t) (hw : w.b = t) :
    w.energy ≤ 2 * v.energy + 2 * t * v.err w := by
  have ht : 0 ≤ t := v.pos.le.trans_eq hv
  have hi : IntervalIntegrable (fun x => 2 * v.Y x) volume 0 t :=
    (v.contY.intervalIntegrable _ _).const_mul 2
  have hj : IntervalIntegrable (fun _ => 2 * v.err w) volume 0 t := intervalIntegrable_const
  have hu : (∫ x in (0:ℝ)..t, w.Y x) ≤ ∫ x in (0:ℝ)..t, 2 * v.Y x + 2 * v.err w := by
    apply intervalIntegral.integral_mono_on ht (w.contY.intervalIntegrable _ _) (hi.add hj)
    intro x hx
    have hg := common_gap hv hw hx
    have ha := norm_le_norm_sub_add (w.u x) (v.u x)
    unfold Trace.Y
    nlinarith only [hg, sq_nonneg (‖w.u x - v.u x‖ - ‖v.u x‖),
      pow_le_pow_left₀ (norm_nonneg _) ha 2]
  rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hu
  unfold Trace.energy
  rw [hw, hv]
  exact hu.trans_eq (by ring)

theorem energy_bound {r : ℝ → Z} (hv : X.Lift a n t none v)
    (hw : X.Lift a n t (some r) w) (he : v.err w < 1) :
    w.energy ≤ 2 * v.energy + 2 * t := by
  refine (energy_comparison hv.tag hw.tag).trans (add_le_add le_rfl ?_)
  exact mul_le_of_le_one_right (mul_nonneg two_pos.le hv.1.le) he.le

end GGHResidualPhysical.Scale
end
