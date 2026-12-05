import LanglandsAssembly.AHVRPNTFixedTailPrincipalCellBound

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailKernel

/-!
# Scalar fixed-tail Abel kernel

This is the fixed-abscissa dual of the moving-width Abel kernel.

Assume a boundary partial-sum envelope grows like (x+1)^a while the shifted
Dirichlet weight decays like x^(-b), with 0 <= a < b. Then the summation-by-
parts kernel

  (x+1)^a * (x^(-b) - (x+1)^(-b))

is bounded by a telescoping multiple of

  x^(a-b) - (x+1)^(a-b).

Consequently every finite tail beginning at x has total weight O(x^(a-b)).
For the AHVRPNT fixed-tail target we take a=b0/2 and b>=b0, hence
a-b <= -b0/2, exactly the frozen tail-rate exponent.

This module is pure real-variable analysis. No arithmetic or RH-level premise
is used.
-/

def fixedTailStep (b x : ℝ) : ℝ :=
  x ^ (-b) - (x + 1) ^ (-b)

def fixedTailKernel (a b x : ℝ) : ℝ :=
  (x + 1) ^ a * fixedTailStep b x

def fixedTailCoefficient (a b : ℝ) : ℝ :=
  (2 : ℝ) ^ a * b / (b - a)

theorem fixedTailStep_nonneg
    (b x : ℝ) (hb : 0 ≤ b) (hx : 0 < x) :
    0 ≤ fixedTailStep b x := by
  unfold fixedTailStep
  exact sub_nonneg.mpr
    (Real.rpow_le_rpow_of_nonpos hx (by linarith)
      (neg_nonpos.mpr hb))

theorem fixedTailCoefficient_nonneg
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a < b) :
    0 ≤ fixedTailCoefficient a b := by
  unfold fixedTailCoefficient
  exact div_nonneg
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hb)
    (sub_nonneg.mpr hab.le)

theorem FIXED_TAIL_KERNEL_STEP
    (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hab : a < b) (hx : 1 ≤ x) :
    fixedTailKernel a b x ≤
      fixedTailCoefficient a b *
        (x ^ (a - b) - (x + 1) ^ (a - b)) := by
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
  unfold fixedTailKernel fixedTailStep fixedTailCoefficient
  calc
    (x + 1) ^ a * (x ^ (-b) - (x + 1) ^ (-b))
        = ((x + 1) ^ a * b) *
            (((x + 1) ^ (-b) - x ^ (-b)) / (-b)) := by
          field_simp [hb.ne'] <;> ring
    _ ≤ ((2 : ℝ) ^ a * b) *
          (((x + 1) ^ (a - b) - x ^ (a - b)) / (a - b)) :=
      hint
    _ = ((2 : ℝ) ^ a * b / (b - a)) *
          (x ^ (a - b) - (x + 1) ^ (a - b)) := by
      field_simp [sub_ne_zero.mpr hab.ne] <;> ring

theorem FIXED_TAIL_KERNEL_SUM_BOUND
    (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hab : a < b) (hx : 1 ≤ x) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      fixedTailKernel a b (x + j)) ≤
      fixedTailCoefficient a b *
        (x ^ (a - b) - (x + N) ^ (a - b)) := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hxN : 1 ≤ x + (N : ℝ) := by positivity
      calc
        _ ≤ fixedTailCoefficient a b *
              (x ^ (a - b) - (x + N) ^ (a - b)) +
            fixedTailCoefficient a b *
              ((x + N) ^ (a - b) -
                ((x + N) + 1) ^ (a - b)) :=
          add_le_add ih
            (FIXED_TAIL_KERNEL_STEP a b (x + N)
              ha hb hab hxN)
        _ = fixedTailCoefficient a b *
              (x ^ (a - b) -
                (x + (N + 1 : ℕ)) ^ (a - b)) := by
          push_cast
          ring

theorem FIXED_TAIL_KERNEL_SUM_LE_START
    (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hab : a < b) (hx : 1 ≤ x) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      fixedTailKernel a b (x + j)) ≤
      fixedTailCoefficient a b * x ^ (a - b) := by
  have hc :=
    fixedTailCoefficient_nonneg a b ha hb.le hab
  have ht :
      0 ≤ (x + N) ^ (a - b) :=
    Real.rpow_nonneg (by positivity) _
  exact
    (FIXED_TAIL_KERNEL_SUM_BOUND a b x ha hb hab hx N).trans
      (mul_le_mul_of_nonneg_left
        (sub_le_self _ ht) hc)

theorem FIXED_TAIL_START_POWER_LE_TARGET
    (b0 b x : ℝ) (hb0 : 0 < b0) (hb : b0 ≤ b)
    (hx : 1 ≤ x) :
    x ^ (b0 / 2 - b) ≤ x ^ (-(b0 / 2)) := by
  apply Real.rpow_le_rpow_of_exponent_le hx
  linarith

end AHVRPNTFixedTailKernel
end LanglandsAssembly
