import MMSMPhysical.LocalNative.PWLift.Spine.Squares

/-! Exact norm balance for the two-order bilinear lift. -/

noncomputable section
open BTierLeanTreeMirror MeasureTheory Filter
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic.PWLift

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {M : Chart d Ω}

def U (M : Chart d Ω) : M.X →L[ℝ] M.X :=
  (2 : ℝ) • (1 : M.X →L[ℝ] M.X) + twice M

def W (M : Chart d Ω) : M.X →L[ℝ] M.X :=
  (3 : ℝ) • twice M - (2 : ℝ) • (1 : M.X →L[ℝ] M.X)

def V (P : ProductFacts M) (i : Fin d) : M.X →L[ℝ] M.X :=
  (4 : ℝ) • M.lower.comp (R P i)

theorem U_apply (M : Chart d Ω) (x : M.X) :
    U M x = (2 : ℝ) • x + twice M x := rfl

theorem W_apply (M : Chart d Ω) (x : M.X) :
    W M x = (3 : ℝ) • twice M x - (2 : ℝ) • x := rfl

theorem V_apply (P : ProductFacts M) (i : Fin d) (x : M.X) :
    V P i x = (4 : ℝ) • M.lower (R P i x) := rfl

private theorem R_pair (P : ProductFacts M) (i : Fin d) (x : M.X) :
    ‖R P i x‖ ^ 2 = -⟪x,R P i (R P i x)⟫_ℝ := by
  change ‖(R P i x).val‖ ^ 2 = -⟪x.val,(R P i (R P i x)).val⟫_ℝ
  rw [M.norm_sq,L2.inner_def,← integral_neg]
  apply integral_congr_ae
  filter_upwards [R_ae P i x,R_sq_ae P i x] with k h₁ h₂
  rw [h₁,h₂,norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,div_pow,real_inner_smul_right,
    real_inner_self_eq_norm_sq,neg_mul,neg_neg]

theorem sum_R_norm_sq (P : ProductFacts M) (x : M.X) :
    (∑ i, ‖R P i x‖ ^ 2) = ‖x‖ ^ 2 - ⟪x,twice M x⟫_ℝ := by
  simp_rw [R_pair P]
  rw [Finset.sum_neg_distrib,← inner_sum,sum_R_sq,inner_sub_right,
    real_inner_self_eq_norm_sq,neg_sub]

private theorem lower_pair (x y : M.X) :
    ⟪x,M.lower y⟫_ℝ = ⟪M.lower x,y⟫_ℝ := by
  change ⟪x.val,(M.lower y).val⟫_ℝ = ⟪(M.lower x).val,y.val⟫_ℝ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [M.lower_ae x,M.lower_ae y] with k hx hy
  rw [hx,hy,real_inner_smul_left,real_inner_smul_right]

theorem sum_V_norm_sq (P : ProductFacts M) (x : M.X) :
    (∑ i, ‖V P i x‖ ^ 2) = 16 * (⟪x,twice M x⟫_ℝ - ‖twice M x‖ ^ 2) := by
  calc
    _ = 16 * ∑ i, ‖R P i (M.lower x)‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [V_apply,← R_lower,norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        mul_pow]
      norm_num
    _ = _ := by
      rw [sum_R_norm_sq]
      change 16 * (‖M.lower x‖ ^ 2 - ⟪M.lower x,M.lower (M.lower (M.lower x))⟫_ℝ) =
        16 * (⟪x,M.lower (M.lower x)⟫_ℝ - ‖M.lower (M.lower x)‖ ^ 2)
      rw [lower_pair (M.lower x) (M.lower (M.lower x)),lower_pair x (M.lower x),
        real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

/-- The nonnegative slack is exactly twice the squared norm of W. -/
theorem energy (P : ProductFacts M) (x : M.X) :
    3 * (‖U M x‖ ^ 2 + ‖W M x‖ ^ 2 + ∑ i, ‖V P i x‖ ^ 2) +
      2 * ‖W M x‖ ^ 2 = 32 * ‖x‖ ^ 2 := by
  rw [sum_V_norm_sq,U_apply,W_apply]
  simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  linarith only [real_inner_comm (twice M x) x]

end MMSMPhysical.LocalNative.Deterministic.PWLift
end
