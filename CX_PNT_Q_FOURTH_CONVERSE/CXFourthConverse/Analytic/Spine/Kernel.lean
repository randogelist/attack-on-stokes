import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.TruncatedPerronPsi
import Mathlib

/-! The two Perron integrals have the same boundary value at the jump. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

open Filter
open scoped Topology

def kernel (y c T : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T,
    (y : ℂ) ^ ((c : ℂ) + t * Complex.I) / ((c : ℂ) + t * Complex.I))

private theorem kernel_off {y c : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) (hc : 0 < c) :
    Tendsto (kernel y c) atTop (𝓝 (if 1 ≤ y then (1 : ℂ) else 0)) := by
  obtain ⟨C, _, hK⟩ := GlobalTheory.PerronPsi.kernel_bound
  have hL : 0 < |Real.log y| := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hy hy1)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_gt_atTop (C * y ^ c / (ε * |Real.log y|))] with T hT hlarge
  rw [dist_eq_norm]
  have hbound : ‖kernel y c T - (if 1 ≤ y then (1 : ℂ) else 0)‖ * (T * |Real.log y|) ≤
      C * y ^ c := (hK y c T hy hc hT).2
  have hlt : C * y ^ c < ε * (T * |Real.log y|) := by
    rw [show ε * (T * |Real.log y|) = T * (ε * |Real.log y|) by ring]
    exact (div_lt_iff₀ (mul_pos hε hL)).mp hlarge
  by_contra! hge
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  exact (not_le_of_gt hlt)
    ((mul_le_mul_of_nonneg_right hge (mul_nonneg hT0 hL.le)).trans hbound)

private theorem kernel_one {c : ℝ} (hc : 0 < c) :
    Tendsto (kernel 1 c) atTop
      (𝓝 ((1 / (2 * Real.pi) : ℂ) * ((2 * (Real.pi / 2) : ℝ) : ℂ))) := by
  have heq : kernel 1 c = fun T : ℝ =>
      (1 / (2 * Real.pi) : ℂ) * ((2 * Real.arctan (T / c) : ℝ) : ℂ) := by
    funext T
    unfold kernel
    rw [← GlobalTheory.PerronKernel.vinv hc.ne' T]
    simp only [Complex.ofReal_one, Complex.one_cpow, one_div]
  rw [heq]
  have hdiv : Tendsto (fun T : ℝ => T / c) atTop atTop :=
    Tendsto.atTop_div_const hc tendsto_id
  have hat : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hcont : Continuous (fun u : ℝ =>
      (1 / (2 * Real.pi) : ℂ) * ((2 * u : ℝ) : ℂ)) := by fun_prop
  exact (hcont.tendsto (Real.pi / 2)).comp (hat.comp hdiv)

theorem kernel_difference (x a : ℝ) (hx : 0 < x) (ha : 0 < a) :
    Tendsto (fun T : ℝ => (x : ℂ) * kernel (x / a) 2 T -
      (a : ℂ) * kernel (x / a) 3 T) atTop (𝓝 ((max (x - a) 0 : ℝ) : ℂ)) := by
  by_cases hxa : x = a
  · subst x
    rw [div_self ha.ne']
    have h₂ := kernel_one (c := 2) (by norm_num)
    have h₃ := kernel_one (c := 3) (by norm_num)
    simpa only [sub_self, max_self, Complex.ofReal_zero] using
      (h₂.const_mul (a : ℂ)).sub (h₃.const_mul (a : ℂ))
  have hy : 0 < x / a := div_pos hx ha
  have hy1 : x / a ≠ 1 := by
    intro h
    exact hxa (by simpa only [one_mul] using (div_eq_iff ha.ne').mp h)
  let b : ℂ := if 1 ≤ x / a then 1 else 0
  have heq : (x : ℂ) * b - (a : ℂ) * b = ((max (x - a) 0 : ℝ) : ℂ) := by
    by_cases h : a ≤ x
    · have hq : 1 ≤ x / a := (one_le_div ha).mpr h
      rw [max_eq_left (sub_nonneg.mpr h)]
      simp [b, hq]
    · have hq : ¬ 1 ≤ x / a := fun h' => h ((one_le_div ha).mp h')
      rw [max_eq_right (sub_nonpos.mpr (lt_of_not_ge h).le)]
      simp [b, hq]
  have h₂ := kernel_off (c := 2) hy hy1 (by norm_num)
  have h₃ := kernel_off (c := 3) hy hy1 (by norm_num)
  rw [← heq]
  exact (h₂.const_mul (x : ℂ)).sub (h₃.const_mul (a : ℂ))

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

end
