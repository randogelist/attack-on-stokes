import LanglandsAssembly.AHVRPNTMovingAbelCoarseKernel
import LanglandsAssembly.AHVRPNTFixedTailKernel

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTMovingAbelScalarKernel

open AHVRPNTSharpCutoff
open AHVRPNTMovingAbelCoarseKernel
open AHVRPNTFixedTailKernel

/-- Scalar growing Abel kernel for the moving-width problem. -/
def movingAbelKernel (a b x : ℝ) : ℝ :=
  (x + 1) ^ a * fixedTailStep b x

/-- Exact scalar coefficient in the regime 0 < b < a. -/
def movingAbelCoefficient (a b : ℝ) : ℝ :=
  (2 : ℝ) ^ a * b / (a - b)

theorem movingAbelCoefficient_nonneg
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b < a) :
    0 ≤ movingAbelCoefficient a b := by
  unfold movingAbelCoefficient
  exact div_nonneg
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hb)
    (sub_nonneg.mpr hba.le)

/--
One-cell growing-kernel estimate.  This is the sign-reversed companion of
FIXED_TAIL_KERNEL_STEP.
-/
theorem MOVING_ABEL_KERNEL_STEP
    (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hba : b < a) (hx : 1 ≤ x) :
    movingAbelKernel a b x ≤
      movingAbelCoefficient a b *
        ((x + 1) ^ (a - b) - x ^ (a - b)) := by
  have hx0 : 0 < x := by linarith
  have hxy : x ≤ x + 1 := by linarith
  have hnot0 : (0 : ℝ) ∉ uIcc x (x + 1) := by
    rw [uIcc_of_le hxy]
    intro hz
    linarith [hz.1]
  have hleft :
      (∫ u in x..(x + 1), u ^ (-b - 1)) =
        ((x + 1) ^ (-b) - x ^ (-b)) / (-b) := by
    have h := integral_rpow
      (a := x) (b := x + 1) (r := -b - 1)
      (Or.inr ⟨by linarith, hnot0⟩)
    simpa only [show -b - 1 + 1 = -b by ring] using h
  have hright :
      (∫ u in x..(x + 1), u ^ (a - b - 1)) =
        ((x + 1) ^ (a - b) - x ^ (a - b)) / (a - b) := by
    have h := integral_rpow
      (a := x) (b := x + 1) (r := a - b - 1)
      (Or.inr ⟨by linarith, hnot0⟩)
    simpa only [show a - b - 1 + 1 = a - b by ring] using h
  have hc (p : ℝ) :
      ContinuousOn (fun u : ℝ => u ^ p) (Icc x (x + 1)) := by
    intro u hu
    exact
      (Real.continuousAt_rpow_const u p
        (Or.inl (ne_of_gt (hx0.trans_le hu.1)))).continuousWithinAt
  have hfi :
      IntervalIntegrable
        (fun u : ℝ => ((x + 1) ^ a * b) * u ^ (-b - 1))
        volume x (x + 1) :=
    ContinuousOn.intervalIntegrable_of_Icc hxy
      (continuousOn_const.mul (hc _))
  have hgi :
      IntervalIntegrable
        (fun u : ℝ => ((2 : ℝ) ^ a * b) * u ^ (a - b - 1))
        volume x (x + 1) :=
    ContinuousOn.intervalIntegrable_of_Icc hxy
      (continuousOn_const.mul (hc _))
  have hcmp :
      ∀ u ∈ Icc x (x + 1),
        ((x + 1) ^ a * b) * u ^ (-b - 1) ≤
          ((2 : ℝ) ^ a * b) * u ^ (a - b - 1) := by
    intro u hu
    have hu0 : 0 < u := hx0.trans_le hu.1
    have hxu : x + 1 ≤ 2 * u := by linarith [hu.1]
    have hp :=
      Real.rpow_le_rpow (by linarith : 0 ≤ x + 1) hxu ha
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hu0.le] at hp
    calc
      ((x + 1) ^ a * b) * u ^ (-b - 1)
          = (x + 1) ^ a * (b * u ^ (-b - 1)) := by ring
      _ ≤ ((2 : ℝ) ^ a * u ^ a) *
          (b * u ^ (-b - 1)) :=
        mul_le_mul_of_nonneg_right hp
          (mul_nonneg hb.le (Real.rpow_nonneg hu0.le _))
      _ = ((2 : ℝ) ^ a * b) *
          (u ^ a * u ^ (-b - 1)) := by ring
      _ = ((2 : ℝ) ^ a * b) * u ^ (a - b - 1) := by
        rw [← Real.rpow_add hu0]
        congr 2
        ring
  have hint :=
    intervalIntegral.integral_mono_on hxy hfi hgi hcmp
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hleft, hright] at hint
  unfold movingAbelKernel fixedTailStep movingAbelCoefficient
  calc
    (x + 1) ^ a * (x ^ (-b) - (x + 1) ^ (-b))
        = ((x + 1) ^ a * b) *
            (((x + 1) ^ (-b) - x ^ (-b)) / (-b)) := by
          field_simp [hb.ne'] <;> ring
    _ ≤ ((2 : ℝ) ^ a * b) *
          (((x + 1) ^ (a - b) - x ^ (a - b)) / (a - b)) :=
      hint
    _ = ((2 : ℝ) ^ a * b / (a - b)) *
          ((x + 1) ^ (a - b) - x ^ (a - b)) := by
      field_simp [sub_ne_zero.mpr hba.ne']
      <;> ring

/-- Finite moving-Abel kernel sum telescopes upward. -/
theorem MOVING_ABEL_KERNEL_SUM_BOUND
    (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hba : b < a) (hx : 1 ≤ x) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      movingAbelKernel a b (x + j)) ≤
      movingAbelCoefficient a b *
        ((x + N) ^ (a - b) - x ^ (a - b)) := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hxN : 1 ≤ x + (N : ℝ) := by positivity
      calc
        _ ≤ movingAbelCoefficient a b *
              ((x + N) ^ (a - b) - x ^ (a - b)) +
            movingAbelCoefficient a b *
              (((x + N) + 1) ^ (a - b) -
                (x + N) ^ (a - b)) :=
          add_le_add ih
            (MOVING_ABEL_KERNEL_STEP a b (x + N)
              ha hb hba hxN)
        _ = movingAbelCoefficient a b *
              ((x + (N + 1 : ℕ)) ^ (a - b) -
                x ^ (a - b)) := by
          push_cast
          ring

/-- Dropping the nonnegative initial power gives the coarse endpoint bound. -/
theorem MOVING_ABEL_KERNEL_SUM_LE_END
    (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hba : b < a) (hx : 1 ≤ x) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      movingAbelKernel a b (x + j)) ≤
      movingAbelCoefficient a b *
        (x + N) ^ (a - b) := by
  have hc :=
    movingAbelCoefficient_nonneg a b ha hb.le hba
  have hstart :
      0 ≤ x ^ (a - b) :=
    Real.rpow_nonneg (by linarith) _
  exact
    (MOVING_ABEL_KERNEL_SUM_BOUND a b x ha hb hba hx N).trans
      (mul_le_mul_of_nonneg_left
        (sub_le_self _ hstart) hc)

/-- The scalar coefficient is exactly the registered coarse moving-Abel
coefficient when b is the actual moving width. -/
theorem movingAbelCoefficient_width_eq_coarse
    (ε : ℝ) (X : ℕ) :
    movingAbelCoefficient ε (width X) =
      coarseAbelCoefficient ε X := by
  unfold movingAbelCoefficient coarseAbelCoefficient
  ring

#print axioms MOVING_ABEL_KERNEL_STEP
#print axioms MOVING_ABEL_KERNEL_SUM_BOUND
#print axioms MOVING_ABEL_KERNEL_SUM_LE_END
#print axioms movingAbelCoefficient_width_eq_coarse

end AHVRPNTMovingAbelScalarKernel
end LanglandsAssembly
