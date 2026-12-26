import Spine.HalfScreen
import Mathlib.Tactic.Ring

/-! A square majorant retaining a multiple of the mixed term. It becomes
an additive estimate after integration against the unweighted measure. -/

namespace SteklovOdd

open MeasureTheory

noncomputable def blockRate (A p : ℝ) : ℝ := A + (1 - A) * p

noncomputable def blockFactor (A p : ℝ) : ℝ := blockRate A p * (1-p) / A

theorem blockRate_pos {A p : ℝ} (ha : 0 < A) (hp : 0 < p) (hu : p ≤ 1) :
    0 < blockRate A p := by
  rw [blockRate, show A + (1-A) * p = p + A * (1-p) by ring]
  exact add_pos_of_pos_of_nonneg hp (mul_nonneg ha.le (sub_nonneg.mpr hu))

theorem blockFactor_nonneg {A p : ℝ} (ha : 0 < A) (hp : 0 < p) (hu : p ≤ 1) :
    0 ≤ blockFactor A p :=
  div_nonneg (mul_nonneg (blockRate_pos ha hp hu).le (sub_nonneg.mpr hu)) ha.le

theorem block_square {A p : ℝ} (ha : 0 < A) (hp : 0 < p) (hu : p ≤ 1) (x y : ℝ) :
    (x+y)^2 ≤ blockFactor A p * x^2 + blockRate A p / p * (p*x+y)^2 := by
  have he : A*p * (blockFactor A p * x^2 + blockRate A p / p * (p*x+y)^2 - (x+y)^2) =
      (1-p) * (p*(1-A)*x - A*y)^2 := by
    have h₁ : blockFactor A p * A = blockRate A p * (1-p) := div_mul_cancel₀ _ ha.ne'
    have h₂ : blockRate A p / p * p = blockRate A p := div_mul_cancel₀ _ hp.ne'
    calc
      _ = p * x^2 * (blockFactor A p * A) + A * (p*x+y)^2 * (blockRate A p / p * p)
            - A*p * (x+y)^2 := by ring
      _ = _ := by rw [h₁, h₂, blockRate]; ring
  apply sub_nonneg.mp
  apply le_of_mul_le_mul_left _ (mul_pos ha hp)
  rw [mul_zero, he]
  exact mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)

private theorem block_max {A p : ℝ} (ha : 0 < A) (hp : 0 < p) (hu : p ≤ 1) (x y q : ℝ) :
    max ((x+y)^2 - blockFactor A p * q) 0 ≤
      blockFactor A p * max (x^2-q) 0 + blockRate A p / p * (p*x+y)^2 := by
  have hk := blockFactor_nonneg ha hp hu
  apply max_le
  · have hm := mul_le_mul_of_nonneg_left (le_max_left (x^2-q) 0) hk
    linarith only [hm, block_square ha hp hu x y]
  · exact add_nonneg (mul_nonneg hk (le_max_right _ _))
      (mul_nonneg (div_nonneg (blockRate_pos ha hp hu).le hp.le) (sq_nonneg _))

theorem excessCost_block {A p : ℝ} (ha : 0 < A) (hp : 0 < p) (hu : p ≤ 1)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (t q : ℝ) :
    excessCost (fun x => f x + g x) t 0 (blockFactor A p * q) ≤
      blockFactor A p * excessCost f t 0 q +
        blockRate A p / p * (∫ x in (0 : ℝ)..Real.pi, (p*f x+g x)^2) := by
  let H (x : ℝ) := max ((f x+g x)^2 - blockFactor A p * q) 0
  let F (x : ℝ) := max ((f x)^2 - q) 0
  let G (x : ℝ) := (p*f x+g x)^2
  have hc : Continuous H := (((hf.add hg).pow 2).sub continuous_const).max continuous_const
  have hF : Continuous F := ((hf.pow 2).sub continuous_const).max continuous_const
  have hG : Continuous G := ((continuous_const.mul hf).add hg).pow 2
  have hi := (hF.intervalIntegrable 0 Real.pi (μ := volume)).const_mul (blockFactor A p)
  have hj := (hG.intervalIntegrable 0 Real.pi (μ := volume)).const_mul (blockRate A p / p)
  have h : (∫ x in (0 : ℝ)..Real.pi, H x) ≤
      blockFactor A p * (∫ x in (0 : ℝ)..Real.pi, F x) +
        blockRate A p / p * (∫ x in (0 : ℝ)..Real.pi, G x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi hj]
    exact intervalIntegral.integral_mono_on Real.pi_pos.le
      (hc.intervalIntegrable _ _) (hi.add hj) (fun x _ => block_max ha hp hu (f x) (g x) q)
  unfold H F G at h
  simp only [excessCost, sub_zero]
  linarith only [h]

end SteklovOdd
