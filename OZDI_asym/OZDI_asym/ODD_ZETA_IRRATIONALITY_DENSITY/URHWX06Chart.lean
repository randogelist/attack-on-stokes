import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Even
import LanglandsAssembly.GrandRHCayleyGeometry

/-!
# WX-06. Cayley coordinates for the shifted L-series

The shift places the disk center at t = 4. On Re t > 3/2 the inverse
identity holds on a neighborhood, so differentiation gives the exact
factor in the change of variables.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHCayleyGeometry
open scoped Topology

def prefixChart (t : ℂ) : ℂ := inversePrimeCayley (t - 1)

theorem chart_center : prefixChart 4 = 0 := by
  norm_num [prefixChart, inversePrimeCayley]

private theorem chart_right {t : ℂ} (ht : 3/2 < t.re) :
    1/2 < (t - 1).re := by
  rw [Complex.sub_re, Complex.one_re]
  linarith only [ht]

theorem chart_disk {t : ℂ} (ht : 3/2 < t.re) :
    prefixChart t ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  exact inversePrimeCayley_norm_lt_one (t - 1) (chart_right ht)

theorem chart_inverse {t : ℂ} (ht : 3/2 < t.re) :
    primeCayley (prefixChart t) = t - 1 :=
  primeCayley_inverse (t - 1) (chart_right ht)

theorem chart_analytic {t : ℂ} (ht : 3/2 < t.re) :
    AnalyticAt ℂ prefixChart t := by
  have ha : AnalyticAt ℂ (fun z : ℂ => z - 1) t :=
    analyticAt_id.sub (analyticAt_const (v := (1 : ℂ)))
  exact (ha.sub (analyticAt_const (v := (3 : ℂ)))).div
    (ha.add (analyticAt_const (v := (2 : ℂ))))
    (inversePrimeCayley_denominator_ne (t - 1) (chart_right ht))

theorem chart_deriv {t : ℂ} (ht : 3/2 < t.re) :
    deriv primeCayley (prefixChart t) * deriv prefixChart t = 1 := by
  have he : primeCayley ∘ prefixChart =ᶠ[𝓝 t] (fun z : ℂ => z - 1) := by
    have hr : ∀ᶠ z : ℂ in 𝓝 t, 3/2 < z.re :=
      (Complex.continuous_re.continuousAt (x := t)).tendsto.eventually (Ioi_mem_nhds ht)
    exact hr.mono fun _ hz => chart_inverse hz
  have ho := (analytic_cayley_disk (prefixChart t) (chart_disk ht)).differentiableAt
  have hc := ho.hasDerivAt.comp t (chart_analytic ht).differentiableAt.hasDerivAt
  exact hc.unique (((hasDerivAt_id' t).sub_const (1 : ℂ)).congr_of_eventuallyEq he)

theorem chart_left {w : ℂ} (hw : ‖w‖ < 1) :
    prefixChart (primeCayley w + 1) = w := by
  have hd : 1 - w ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at hw
    exact lt_irrefl _ hw
  rw [prefixChart, add_sub_cancel_right, inversePrimeCayley]
  apply (div_eq_iff (inversePrimeCayley_denominator_ne _ (primeCayley_right hw))).mpr
  unfold primeCayley
  field_simp [hd] <;> ring

#print axioms chart_center
#print axioms chart_disk
#print axioms chart_inverse
#print axioms chart_analytic
#print axioms chart_deriv
#print axioms chart_left

#print axioms chart_right

end Secondgen.Admission.OddURH.WX06

end
