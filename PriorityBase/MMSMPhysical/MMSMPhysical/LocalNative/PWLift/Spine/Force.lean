import MMSMPhysical.LocalNative.PWLift.Spine.Rate
import MMSMPhysical.LocalNative.PWLift.Spine.Bound
import Mathlib.Tactic.Abel

/-! Quantitative estimates for the normalized rate in order-two coordinates. -/
noncomputable section
open BTierLeanTreeMirror MeasureTheory Filter
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic.PWLift
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {M : Chart d Ω}

theorem sub_twice_bound (M : Chart d Ω) (x : M.X) : ‖x - twice M x‖ ≤ ‖x‖ := by
  rw [← one_mul ‖x‖]
  apply M.scale_bound _ _ zero_le_one
  filter_upwards [Lp.coeFn_sub x.val (twice M x).val, M.lower_ae (M.lower x),
    M.lower_ae x] with k hd h₂ h₁
  change ‖(x.val - (twice M x).val) k‖ ≤ _
  rw [hd, Pi.sub_apply]
  change ‖x.val k - (M.lower (M.lower x)).val k‖ ≤ _
  let a := (M.bessel k)⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr (M.bessel_pos k).le
  have hb : a ≤ 1 := inv_le_one_of_one_le₀ (M.one_le_bessel k)
  have hc : a * a ≤ 1 := (mul_le_mul hb hb ha zero_le_one).trans_eq (one_mul _)
  have he : x.val k - (a * a) • x.val k = (1 - a * a) • x.val k := by
    rw [sub_smul, one_smul]
  rw [h₂, h₁, smul_smul, he, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hc)]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg ha ha)) (norm_nonneg _)

def normalizedRate (P : ProductFacts M) (ν : MMSM.RealViscosity) (x : M.X) : M.X :=
  (-ν.val) • (x - twice M x) - up P (graphBase P) x x

theorem twice_normalizedRate (P : ProductFacts M) (h : Translation.AdditiveWave M)
    (ν : MMSM.RealViscosity) (x : M.X) :
    twice M (normalizedRate P ν x) = timeRHS P ν (twice M x) := by
  change twice M (normalizedRate P ν x) = (-ν.val) • (twice M x - twice M (twice M x)) -
    graphBase P (twice M x) (twice M x)
  rw [normalizedRate, map_sub, map_smul, map_sub, ← lift_eq P (graph_cov P h)]

private theorem linear_bound (M : Chart d Ω) (ν : MMSM.RealViscosity) (x : M.X) :
    ‖(-ν.val) • (x - twice M x)‖ ≤ ν.val * ‖x‖ := by
  rw [norm_smul, norm_neg, Real.norm_of_nonneg ν.property.le]
  exact mul_le_mul_of_nonneg_left (sub_twice_bound M x) ν.property.le

private theorem nonlinear_bound (P : ProductFacts M) (x y : M.X) :
    ‖up P (graphBase P) x y‖ ≤ (4 / 3 : ℝ) * ‖graphBase P‖ * ‖x‖ * ‖y‖ := by
  apply ((up P (graphBase P)).le_opNorm₂ x y).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (up_bound P (graphBase P)) (norm_nonneg x)) (norm_nonneg y)

theorem normalizedRate_bound (P : ProductFacts M) (ν : MMSM.RealViscosity) (x : M.X) :
    ‖normalizedRate P ν x‖ ≤ ν.val * ‖x‖ + (4 / 3 : ℝ) * ‖graphBase P‖ * ‖x‖ ^ 2 := by
  unfold normalizedRate
  apply (norm_sub_le _ _).trans
  rw [pow_two, ← mul_assoc ((4 / 3 : ℝ) * ‖graphBase P‖)]
  exact add_le_add (linear_bound M ν x) (nonlinear_bound P x x)

theorem normalizedRate_sub_bound (P : ProductFacts M) (ν : MMSM.RealViscosity) (x y : M.X) :
    ‖normalizedRate P ν x - normalizedRate P ν y‖ ≤
      (ν.val + (4 / 3 : ℝ) * ‖graphBase P‖ * (‖x‖ + ‖y‖)) * ‖x - y‖ := by
  let F := up P (graphBase P)
  have he : normalizedRate P ν x - normalizedRate P ν y =
      (-ν.val) • ((x - y) - twice M (x - y)) - (F (x - y) x + F y (x - y)) := by
    have hl : (x - y) - twice M (x - y) = (x - twice M x) - (y - twice M y) := by
      rw [map_sub]
      abel
    have hf : F (x-y) x = F x x - F y x :=
      congrArg (fun A : M.X →L[ℝ] M.X => A x) (map_sub F x y)
    rw [hl, smul_sub, hf, map_sub (F y)]
    change ((-ν.val) • (x - twice M x) - F x x) - ((-ν.val) • (y - twice M y) - F y y) = _
    abel
  rw [he]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (linear_bound M ν (x-y)) ((norm_add_le (F (x-y) x) (F y (x-y))).trans
    (add_le_add (nonlinear_bound P (x-y) x) (nonlinear_bound P y (x-y))))).trans_eq
  ring

theorem normalizedRate_ball (P : ProductFacts M) (ν : MMSM.RealViscosity)
    {r : ℝ} {x : M.X} (hx : ‖x‖ ≤ r) :
    ‖normalizedRate P ν x‖ ≤ ν.val * r + (4 / 3 : ℝ) * ‖graphBase P‖ * r ^ 2 := by
  apply (normalizedRate_bound P ν x).trans
  exact add_le_add (mul_le_mul_of_nonneg_left hx ν.property.le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) (by positivity))

theorem normalizedRate_sub_ball (P : ProductFacts M) (ν : MMSM.RealViscosity)
    {r : ℝ} {x y : M.X} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖normalizedRate P ν x - normalizedRate P ν y‖ ≤
      (ν.val + (8 / 3 : ℝ) * ‖graphBase P‖ * r) * ‖x - y‖ := by
  apply (normalizedRate_sub_bound P ν x y).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply add_le_add le_rfl
  calc
    _ ≤ (4 / 3 : ℝ) * ‖graphBase P‖ * (r + r) :=
      mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity)
    _ = _ := by ring

end MMSMPhysical.LocalNative.Deterministic.PWLift
end
