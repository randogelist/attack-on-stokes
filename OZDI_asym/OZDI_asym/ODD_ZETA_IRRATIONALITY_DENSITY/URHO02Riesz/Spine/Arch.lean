import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Ring

/-!
The first Riesz weight against a single archimedean parameter.
On the positive real interval the complex power is continuous even
when the real part of the exponent vanishes.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

def archTerm (x : ℝ) (μ : ℂ) : ℝ :=
  ∫ t in (1 : ℝ)..x, (1 - t / x) * (((t : ℂ) ^ (-μ)).re / t)

theorem archTerm_le_log {x : ℝ} (hx : 1 ≤ x) {μ : ℂ} (hμ : 0 ≤ μ.re) :
    archTerm x μ ≤ Real.log x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hne : ∀ t ∈ Set.Icc (1 : ℝ) x, t ≠ 0 :=
    fun _ ht => (zero_lt_one.trans_le ht.1).ne'
  have hc : ContinuousOn (fun t : ℝ => ((t : ℂ) ^ (-μ)).re) (Set.Icc 1 x) := by
    intro t ht
    have hp := Complex.continuousAt_ofReal_cpow_const t (-μ) (Or.inr (hne t ht))
    exact (Complex.continuous_re.continuousAt.comp hp).continuousWithinAt
  have hw : ContinuousOn (fun t : ℝ => 1 - t / x) (Set.Icc 1 x) :=
    continuousOn_const.sub (continuousOn_id.div_const x)
  have hi : ContinuousOn (fun t : ℝ => 1 / t) (Set.Icc 1 x) :=
    continuousOn_const.div continuousOn_id hne
  unfold archTerm
  calc
    _ ≤ ∫ t in (1 : ℝ)..x, 1 / t := by
      refine intervalIntegral.integral_mono_on hx
        (ContinuousOn.intervalIntegrable_of_Icc hx (hw.mul (hc.div continuousOn_id hne)))
        (ContinuousOn.intervalIntegrable_of_Icc hx hi) ?_
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans_le ht.1
      have hpow : ((t : ℂ) ^ (-μ)).re ≤ 1 := by
        refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos ht.1 (neg_nonpos.mpr hμ)
      have hw0 : 0 ≤ 1 - t / x := sub_nonneg.mpr ((div_le_one hx0).mpr ht.2)
      have hw1 : 1 - t / x ≤ 1 := sub_le_self _ (div_nonneg ht0.le hx0.le)
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow ht0.le) hw0).trans
        (mul_le_of_le_one_left (div_nonneg zero_le_one ht0.le) hw1)
    _ = _ := by rw [integral_one_div_of_pos zero_lt_one hx0, div_one]

theorem archTerm_le {x : ℝ} (hx : 1 ≤ x) {μ : ℂ} (hμ : 0 ≤ μ.re) :
    archTerm x μ ≤ 2 * x ^ ((1 : ℝ) / 2) := by
  calc
    _ ≤ Real.log x := archTerm_le_log hx hμ
    _ ≤ x ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
      Real.log_le_rpow_div (zero_le_one.trans hx) (half_pos zero_lt_one)
    _ = _ := by ring

end Secondgen.Admission.OddURH.O02Riesz

end
