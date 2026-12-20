import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Reading
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform error of truncating the Bessel series

At index q, replacing y by 4y multiplies the term by 4^q. On the omitted
tail this pays for exp(32t). The change in Gaussian weight costs at most
exp(3t) after completing a square. No upper bound on y is needed.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

variable {t y : ℝ}

private theorem rescaledTerm_le (ht : 0 ≤ t) (hy : 0 ≤ y)
    (q : ℕ) (hq : 32 * t ≤ (q : ℝ)) :
    Real.exp (32 * t) * kernelTerm t y q ≤ kernelTerm t (4 * y) q := by
  have he : Real.exp (32 * t) ≤ (4 : ℝ) ^ q := by
    calc
      Real.exp (32 * t) ≤ Real.exp (q : ℝ) := Real.exp_le_exp.mpr hq
      _ = Real.exp 1 ^ q := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (4 : ℝ) ^ q := pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_one_lt_three.le.trans (by norm_num)) q
  refine (mul_le_mul_of_nonneg_right he (kernelTerm_nonneg ht hy q)).trans_eq ?_
  unfold kernelTerm
  rw [show t * (4 * y) = 4 * (t * y) by ring,
    mul_pow (4 : ℝ) (t * y), mul_div_assoc]

private theorem rescaledSeries_le (ht : 0 ≤ t) (hy : 0 ≤ y)
    (k : ℕ) (hk : 32 * t ≤ (k : ℝ)) :
    Real.exp (32 * t) * ((∑' q, kernelTerm t y q) -
      ∑ q ∈ Finset.range k, kernelTerm t y q) ≤ ∑' q, kernelTerm t (4 * y) q := by
  have hy4 : 0 ≤ 4 * y := by positivity
  have ha := kernel_summable ht hy
  have hb := kernel_summable ht hy4
  have ha' := (summable_nat_add_iff k).mpr ha
  have hb' := (summable_nat_add_iff k).mpr hb
  rw [← ha.sum_add_tsum_nat_add k, add_sub_cancel_left, ← tsum_mul_left]
  calc
    _ ≤ ∑' q, kernelTerm t (4 * y) (q + k) := by
      refine (ha'.mul_left (Real.exp (32 * t))).tsum_le_tsum ?_ hb'
      intro q
      exact rescaledTerm_le ht hy (q + k) (hk.trans (Nat.cast_le.mpr (Nat.le_add_left k q)))
    _ ≤ ∑' q, kernelTerm t (4 * y) q := by
      rw [← hb.sum_add_tsum_nat_add k]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun q _ => kernelTerm_nonneg ht hy4 q)

private theorem rescaledGaussian_le (ht : 0 ≤ t) (hy4 : 0 ≤ 4 * y) :
    3 * y - 32 * t + -(Real.sqrt t - Real.sqrt (4 * y)) ^ 2 ≤ -29 * t := by
  have hs := sq_nonneg (4 * Real.sqrt t - Real.sqrt (4 * y))
  rw [sub_sq, mul_pow, Real.sq_sqrt ht, Real.sq_sqrt hy4] at hs
  rw [sub_sq, Real.sq_sqrt ht, Real.sq_sqrt hy4]
  nlinarith only [hs]

theorem kernel_sub_short_le_real (ht : 0 ≤ t) (hy : 0 ≤ y) :
    |kernel t y - shortKernel t y| ≤ t * Real.exp (-29 * t) := by
  have hy4 : 0 ≤ 4 * y := by positivity
  have hs := rescaledSeries_le ht hy (⌊32 * t⌋₊ + 1) (Nat.lt_succ_floor (32 * t)).le
  have he : Real.exp (-t - y) =
      Real.exp (3 * y - 32 * t) * Real.exp (-t - 4 * y) * Real.exp (32 * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr (shortKernel_bounds ht hy).2)]
  calc
    kernel t y - shortKernel t y =
        (Real.exp (3 * y - 32 * t) * (t * Real.exp (-t - 4 * y))) *
          (Real.exp (32 * t) * ((∑' q, kernelTerm t y q) -
            ∑ q ∈ Finset.range (⌊32 * t⌋₊ + 1), kernelTerm t y q)) := by
      unfold kernel shortKernel
      rw [he]
      ring
    _ ≤ (Real.exp (3 * y - 32 * t) * (t * Real.exp (-t - 4 * y))) *
          (∑' q, kernelTerm t (4 * y) q) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = Real.exp (3 * y - 32 * t) * kernel t (4 * y) := by
      rw [kernel, mul_assoc]
    _ ≤ Real.exp (3 * y - 32 * t) *
          (t * Real.exp (-(Real.sqrt t - Real.sqrt (4 * y)) ^ 2)) :=
      mul_le_mul_of_nonneg_left (kernel_le ht hy4) (Real.exp_pos _).le
    _ = t * Real.exp (3 * y - 32 * t + -(Real.sqrt t - Real.sqrt (4 * y)) ^ 2) := by
      rw [Real.exp_add]
      ring
    _ ≤ t * Real.exp (-29 * t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (rescaledGaussian_le ht hy4)) ht

theorem kernel_sub_short_le (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |kernel n y - shortKernel n y| ≤ (n : ℝ) * Real.exp (-29 * (n : ℝ)) :=
  kernel_sub_short_le_real (Nat.cast_nonneg n) hy

#print axioms kernel_sub_short_le_real
#print axioms kernel_sub_short_le

end Secondgen.Admission.OddURH.RadialHeat

end
