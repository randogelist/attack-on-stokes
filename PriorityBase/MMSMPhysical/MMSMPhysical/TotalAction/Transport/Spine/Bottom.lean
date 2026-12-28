import MMSMPhysical.TotalAction.Transport.Spine.Bernstein

/-! BX39. Separate low ball estimate for (90). No induction hypotheses. -/
noncomputable section
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace MMSMPhysical.TotalAction.Realize.R05

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ν k E : ℝ} {d : ℕ} {u w lap adv : H}

/-- Only the two values of transport on the low and high inputs are
needed at the bottom. They sum to the projected nonlinear term. -/
structure Bottom (d : ℕ) (k E : ℝ) (u w lap adv : H) where
  ball : FourierPiece d
  radius : ball.radius = k
  mass : ball.mass ≤ E
  D : ℝ
  diffusion : ⟪w, lap⟫ = -D
  coercive : k ^ 2 * ‖w‖ ^ 2 ≤ D
  low : H
  high : H
  split : adv = low + high
  cancel : ⟪w, high⟫ = 0
  product : ‖low‖ ≤ ‖u‖ * ball.grad

theorem Bottom.grad (p : Bottom d k E u w lap adv) (hd : 3 ≤ d) (hk : 0 < k) :
    p.ball.grad ≤ k * Real.sqrt (k ^ d * E) := by
  refine (p.ball.grad_le p.radius.le).trans (mul_le_mul_of_nonneg_left ?_ hk.le)
  have hc : kappa d ≤ 1 := (kappa_le hd).trans (by norm_num)
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hc).trans
    (p.ball.weight_le p.radius p.mass)

/-- The low-frequency estimate at the eligible radius. The inequality
is obtained with κ ≤ 1, so it remains valid at κ ≤ 1/3. -/
theorem Bottom.rate (p : Bottom d k E u w lap adv) (hd : 3 ≤ d)
    (hv : 0 < ν) (hk : 0 < k) (hu : ‖u‖ ^ 2 ≤ E) (hw : ‖w‖ ^ 2 ≤ E)
    (hs : k ^ (((d : ℝ) - 2) / 2) * Real.sqrt E ≤ epsilon d * ν) :
    (2 * ⟪w, ν • lap - adv⟫) / 2 + ν * k ^ 2 * ‖w‖ ^ 2 ≤
      epsilon d * ν * k ^ 2 * E := by
  have he := (sq_nonneg _).trans hu
  have hwu : ‖w‖ * ‖u‖ ≤ E := by
    linarith only [hu, hw, sq_nonneg (‖w‖ - ‖u‖)]
  have hwk := p.product.trans (mul_le_mul_of_nonneg_left (p.grad hd hk) (norm_nonneg u))
  have hsplit : k ^ ((d : ℝ) / 2) = k ^ (((d : ℝ) - 2) / 2) * k := by
    rw [show (d : ℝ) / 2 = ((d : ℝ) - 2) / 2 + 1 by ring,
      Real.rpow_add hk, Real.rpow_one]
  have hadv : ⟪w, adv⟫ = ⟪w, p.low⟫ := by
    calc
      _ = ⟪w, p.low + p.high⟫ := congrArg (fun z : H => ⟪w, z⟫) p.split
      _ = _ := by rw [inner_add_right, p.cancel, add_zero]
  rw [inner_sub_right, real_inner_smul_right, p.diffusion, hadv]
  calc
    _ ≤ -⟪w, p.low⟫ := by
      linarith only [mul_le_mul_of_nonneg_left p.coercive hv.le]
    _ ≤ ‖w‖ * ‖p.low‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖w‖ * (‖u‖ * (k * Real.sqrt (k ^ d * E))) :=
      mul_le_mul_of_nonneg_left hwk (norm_nonneg w)
    _ ≤ E * (k * Real.sqrt (k ^ d * E)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hwu (by positivity)
    _ = (k ^ (((d : ℝ) - 2) / 2) * Real.sqrt E) * k ^ 2 * E := by
      rw [Real.sqrt_mul (pow_nonneg hk.le _), root_power hk.le, hsplit]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) he

end MMSMPhysical.TotalAction.Realize.R05
end
