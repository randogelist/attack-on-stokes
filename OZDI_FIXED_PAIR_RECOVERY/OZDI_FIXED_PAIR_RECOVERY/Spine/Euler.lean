import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A centered logarithmic Euler product for Γ(1-z)

For a finite product the normalization relative to GammaSeq is exactly
1 + (1-z)/n. Keeping that factor avoids replacing a finite gamma product
by its limiting value inside another sum.
-/

open Filter
open scoped Topology

namespace OZDI.FixedPair

private theorem euler_factor_ne (z : ℂ) (hz : ‖z‖ < 1 / 2) (j : ℕ) :
    1 - z + (j : ℂ) ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re,
    Complex.natCast_re, Complex.zero_re] at hr
  linarith [Complex.re_le_norm z, show 0 ≤ (j : ℝ) by positivity]

private theorem centered_euler_product (z : ℂ) (hz : ‖z‖ < 1 / 2) (n : ℕ) :
    Complex.exp (∑ j ∈ Finset.range n, (-Complex.log (1 - z / ((j : ℂ) + 1)) -
      z / ((j : ℂ) + 1))) =
    ((n.factorial : ℂ) / ∏ j ∈ Finset.range n, (1 - z + (j : ℂ))) /
      Complex.exp ((harmonic n : ℂ) * z) := by
  have he (j : ℕ) : Complex.exp (-Complex.log (1 - z / ((j : ℂ) + 1))) =
      ((j + 1 : ℕ) : ℂ) / (1 - z + (j : ℂ)) := by
    have hj : (j : ℂ) + 1 ≠ 0 := by
      rw [← Nat.cast_add_one]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hq : 1 - z / ((j : ℂ) + 1) = (1 - z + (j : ℂ)) / ((j : ℂ) + 1) := by
      field_simp [hj]
      <;> ring
    rw [hq, Complex.exp_neg, Complex.exp_log (div_ne_zero (euler_factor_ne z hz j) hj),
      inv_div, Nat.cast_add_one]
  have hs : (∑ j ∈ Finset.range n, z / ((j : ℂ) + 1)) = (harmonic n : ℂ) * z := by
    rw [harmonic, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Rat.cast_inv, Rat.cast_natCast, Nat.cast_add_one, div_eq_mul_inv, mul_comm]
  rw [Finset.sum_sub_distrib, Complex.exp_sub, Complex.exp_sum, hs]
  simp_rw [he]
  rw [Finset.prod_div_distrib, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]

theorem gamma_limit (z : ℂ) (hz : ‖z‖ < 1 / 2) :
    Tendsto (fun n : ℕ => Complex.exp (∑ j ∈ Finset.range n,
      (-Complex.log (1 - z / ((j : ℂ) + 1)) - z / ((j : ℂ) + 1)))) atTop
      (𝓝 (Complex.Gamma (1 - z) *
        Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z))) := by
  have hh : Tendsto (fun n : ℕ => (harmonic n : ℂ) - Complex.log (n : ℂ))
      atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_ratCast, Complex.natCast_log]
      using Real.tendsto_harmonic_sub_log.ofReal
  have hcorr : Tendsto (fun n : ℕ => 1 + (1 - z) * (n : ℂ)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul (1 - z)).const_add 1)
  have ht := ((Complex.GammaSeq_tendsto_Gamma (1 - z)).mul hcorr).mul
    (hh.neg.mul_const z).cexp
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hp : (n : ℂ) ^ (1 - z) = (n : ℂ) / Complex.exp (Complex.log (n : ℂ) * z) := by
    rw [Complex.cpow_sub _ _ hn', Complex.cpow_one, Complex.cpow_def_of_ne_zero hn' z]
  have he : Complex.exp (-((harmonic n : ℂ) - Complex.log (n : ℂ)) * z) =
      Complex.exp (Complex.log (n : ℂ) * z) / Complex.exp ((harmonic n : ℂ) * z) := by
    rw [← Complex.exp_sub]
    congr 1
    ring
  have hc : 1 + (1 - z) * (n : ℂ)⁻¹ = (1 - z + (n : ℂ)) / (n : ℂ) := by
    field_simp [hn']
    <;> ring
  have hprod : (∏ j ∈ Finset.range n, (1 - z + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => euler_factor_ne z hz j
  rw [centered_euler_product z hz n, Complex.GammaSeq, Finset.prod_range_succ,
    hp, he, hc]
  field_simp [hn', hprod, euler_factor_ne z hz n, Complex.exp_ne_zero]
  <;> ring

end OZDI.FixedPair
