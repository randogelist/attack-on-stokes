import MMSMPhysical.LocalNative.PWLift.Spine.Lift
import MMSMPhysical.LocalNative.PWLift.Spine.Energy
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Module

/-! K01–K02. The norm cost of a lift is independent of the number of
spatial directions. The original flux may still depend on dimension. -/
noncomputable section
open BTierLeanTreeMirror MeasureTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic.PWLift
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {M : Chart d Ω}

private theorem first_twice (P : ProductFacts M) (F : Bil M) (i : Fin d) (x y : M.X) :
    firstLift P i (firstLift P i F) x y =
      (F (R P i (R P i x)) (twice M y) + F (M.lower (R P i x)) (M.lower (R P i y))) +
      (F (M.lower (R P i x)) (M.lower (R P i y)) + F (twice M x) (R P i (R P i y))) := by
  simp only [first_apply, R_lower, twice, ContinuousLinearMap.comp_apply]

private theorem left_sum (P : ProductFacts M) (F : Bil M) (x y : M.X) :
    ∑ i, F (R P i (R P i x)) y = F (twice M x - x) y := by
  change ∑ i, F.flip y (R P i (R P i x)) = F.flip y (twice M x - x)
  rw [← map_sum, sum_R_sq]

private theorem right_sum (P : ProductFacts M) (F : Bil M) (x y : M.X) :
    ∑ i, F x (R P i (R P i y)) = F x (twice M y - y) := by
  rw [← map_sum, sum_R_sq]

private theorem mixed_sum (P : ProductFacts M) (F : Bil M) (x y : M.X) :
    ∑ i, F (V P i x) (V P i y) =
      (16 : ℝ) • ∑ i, F (M.lower (R P i x)) (M.lower (R P i y)) := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [V_apply, map_smul, _root_.smul_apply, smul_smul]
  norm_num

/- Keep the bilinear expansion independent of the chart and its multipliers. -/
private theorem factor_algebra {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X →L[ℝ] X →L[ℝ] X) (x y a b c : X) :
    (8 : ℝ) • (F a b - ((F (a - x) b + c) + (c + F a (b - y)))) =
      F ((2 : ℝ) • x + a) ((2 : ℝ) • y + b) -
        F ((3 : ℝ) • a - (2 : ℝ) • x) ((3 : ℝ) • b - (2 : ℝ) • y) - (16 : ℝ) • c := by
  simp only [map_add, map_sub, map_smul,
    _root_.add_apply, _root_.sub_apply, _root_.smul_apply]
  module

/-- The factorization uses ordered bilinear arguments throughout. -/
theorem factor (P : ProductFacts M) (F : Bil M) (x y : M.X) :
    (8 : ℝ) • up P F x y =
      F (U M x) (U M y) - F (W M x) (W M y) - ∑ i, F (V P i x) (V P i y) := by
  rw [up_apply, mixed_sum]
  simp_rw [first_twice P F]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      left_sum, right_sum]
  simp only [U_apply, W_apply]
  exact factor_algebra F x y (twice M x) (twice M y)
    (∑ i, F (M.lower (R P i x)) (M.lower (R P i y)))

private def weights (P : ProductFacts M) (x : M.X) : Option (Option (Fin d)) → ℝ
  | none => ‖U M x‖
  | some none => ‖W M x‖
  | some (some i) => ‖V P i x‖

private def slots (d : ℕ) : Finset (Option (Option (Fin d))) :=
  Finset.insertNone (Finset.insertNone (Finset.univ : Finset (Fin d)))

private theorem weights_sq (P : ProductFacts M) (x : M.X) :
    (∑ i ∈ slots d, weights P x i ^ 2) ≤ (32 / 3 : ℝ) * ‖x‖ ^ 2 := by
  simp only [slots, Finset.sum_insertNone, weights]
  linarith only [energy P x, sq_nonneg ‖W M x‖]

private theorem paired_bound (P : ProductFacts M) (x y : M.X) :
    ‖U M x‖ * ‖U M y‖ + ‖W M x‖ * ‖W M y‖ + ∑ i, ‖V P i x‖ * ‖V P i y‖ ≤
      (32 / 3 : ℝ) * ‖x‖ * ‖y‖ := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (slots d) (weights P x) (weights P y)
  have he := h.trans (mul_le_mul (weights_sq P x) (weights_sq P y)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  simp only [slots, Finset.sum_insertNone, weights, ← add_assoc] at he
  exact he.trans_eq (by ring)

/-- View the same map through the bundled real normed space used in
Mixed.windowFlux and Tensor.windowP. No rescaling of the arguments. -/
def windowBil (M : Chart d Ω) (F : Bil M) :
    M.window.X →L[ℝ] M.window.X →L[ℝ] M.window.X := F

theorem windowBil_apply (M : Chart d Ω) (F : Bil M) (x y : M.X) :
    windowBil M F x y = F x y := rfl

theorem up_apply_bound (P : ProductFacts M) (F : Bil M) (x y : M.X) :
    ‖up P F x y‖ ≤ (4 / 3 : ℝ) * ‖windowBil M F‖ * ‖x‖ * ‖y‖ := by
  have h (u v : M.X) : ‖F u v‖ ≤ ‖windowBil M F‖ * (‖u‖ * ‖v‖) := by
    rw [← mul_assoc]
    exact (windowBil M F).le_opNorm₂ u v
  have hs : ‖∑ i, F (V P i x) (V P i y)‖ ≤ ‖windowBil M F‖ * ∑ i, ‖V P i x‖ * ‖V P i y‖ := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h _ _)
  have hb : (8 : ℝ) * ‖up P F x y‖ ≤ ‖windowBil M F‖ * ((32 / 3 : ℝ) * ‖x‖ * ‖y‖) := by
    calc
      _ = ‖(8 : ℝ) • up P F x y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
      _ ≤ ‖F (U M x) (U M y)‖ + ‖F (W M x) (W M y)‖ + ‖∑ i, F (V P i x) (V P i y)‖ := by
        rw [factor]
        exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ ‖windowBil M F‖ * (‖U M x‖ * ‖U M y‖ + ‖W M x‖ * ‖W M y‖ +
          ∑ i, ‖V P i x‖ * ‖V P i y‖) := by
        rw [mul_add, mul_add]
        exact add_le_add (add_le_add (h _ _) (h _ _)) hs
      _ ≤ _ := mul_le_mul_of_nonneg_left (paired_bound P x y) (windowBil M F).opNorm_nonneg
  linarith only [hb]

theorem lift_coeff_nonneg (M : Chart d Ω) (F : Bil M) :
    0 ≤ (4 / 3 : ℝ) * ‖windowBil M F‖ :=
  mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) (windowBil M F).opNorm_nonneg

/-- One lift has norm at most 4/3 times the incoming bilinear norm. -/
theorem up_bound (P : ProductFacts M) (F : Bil M) :
    ‖windowBil M (up P F)‖ ≤ (4 / 3 : ℝ) * ‖windowBil M F‖ :=
  (windowBil M (up P F)).opNorm_le_bound₂ (lift_coeff_nonneg M F) (up_apply_bound P F)

theorem iterate_bound (P : ProductFacts M) (F : Bil M) (n : ℕ) :
    ‖windowBil M (iterateUp P F n)‖ ≤ (4 / 3 : ℝ) ^ n * ‖windowBil M F‖ := by
  induction n with
  | zero =>
    change ‖windowBil M F‖ ≤ (4 / 3 : ℝ) ^ 0 * ‖windowBil M F‖
    simp only [pow_zero, one_mul, le_refl]
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (up_bound P (iterateUp P F n)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

end MMSMPhysical.LocalNative.Deterministic.PWLift
end
