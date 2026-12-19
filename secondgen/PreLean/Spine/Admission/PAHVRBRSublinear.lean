import PreLean.Spine.Admission.PAHVRBRAsymptotics
import Mathlib.Data.Nat.Sqrt

/-!
# Sublinear depth in an exponential estimate

When the depth is sublinear, its factor `4 ^ (d N)` contributes zero
to the limiting logarithmic rate. The integer square root gives one
such depth tending to infinity.
-/

namespace Secondgen.Admission

open Filter
open scoped Topology

theorem brSublinear_log_bound (d : ℕ → ℕ)
    (hd : Tendsto (fun N => (d N : ℝ) / (N : ℝ)) atTop (𝓝 0))
    (C a : ℝ) (hC : 0 ≤ C) (ha : 1 ≤ a) :
    Tendsto (fun N => Real.log ((1 + C) * 4 ^ d N * a ^ N) / (N : ℝ))
      atTop (𝓝 (Real.log a)) := by
  have hc : Tendsto (fun N : ℕ => Real.log (1 + C) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := (hc.add (hd.mul_const (Real.log 4))).add_const (Real.log a)
  simp only [zero_mul, zero_add] at ht
  have h1 : 0 < 1 + C := add_pos_of_pos_of_nonneg zero_lt_one hC
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  have ha0 : a ≠ 0 := (zero_lt_one.trans_le ha).ne'
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Real.log_mul (mul_ne_zero h1.ne' (pow_ne_zero (d N) h4)) (pow_ne_zero N ha0),
    Real.log_mul h1.ne' (pow_ne_zero (d N) h4), Real.log_pow, Real.log_pow,
    add_div, add_div, mul_div_cancel_left₀ _ hn, div_mul_eq_mul_div]

theorem brSqrt_sublinear :
    Tendsto Nat.sqrt atTop atTop ∧
      Tendsto (fun N => (Nat.sqrt N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    exact (eventually_ge_atTop (m * m)).mono fun _ hn => Nat.le_sqrt.mpr hn
  have ht : Tendsto (fun N : ℕ => 1 / (Nat.sqrt N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs)
  refine ⟨hs, squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ ht⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), hs.eventually_gt_atTop 0] with N hN hroot
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hroot)).mpr
  rw [one_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.sqrt_le N)

end Secondgen.Admission
