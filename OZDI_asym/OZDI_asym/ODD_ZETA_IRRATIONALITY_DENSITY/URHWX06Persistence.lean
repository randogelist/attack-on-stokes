import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrand
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Persistence of a completion zero under local uniform convergence

On a sufficiently small sphere about a zero, the normalized completion
has strictly positive minimum modulus. If a polynomial had no root in
the closed disk, the maximum modulus principle for its reciprocal would
contradict the strict inequality between the center and boundary values.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter Metric
open Secondgen.Admission.OddURH.GrandReadout
open scoped Topology

private theorem root_of_boundary (p : Polynomial ℂ) (hp : p ≠ 0)
    {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hb : ∀ w ∈ sphere z r, ‖p.eval z‖ < ‖p.eval w‖) :
    ∃ w ∈ p.roots, ‖w - z‖ ≤ r := by
  by_contra hn
  have hne (w : ℂ) (hw : w ∈ closedBall z r) : p.eval w ≠ 0 := by
    intro he
    exact hn ⟨w, (Polynomial.mem_roots hp).mpr he,
      by simpa only [mem_closedBall, dist_eq_norm] using hw⟩
  have hd : DiffContOnCl ℂ (fun w : ℂ => (p.eval w)⁻¹) (ball z r) := by
    apply DifferentiableOn.diffContOnCl
    intro w hw
    exact ((p.differentiable w).inv (hne w (closure_ball_subset_closedBall hw))).differentiableWithinAt
  have hz : z ∈ ball z r := mem_ball_self hr
  obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    Metric.isBounded_ball ⟨z, hz⟩ hd
  have hi : ‖(p.eval z)⁻¹‖ ≤ ‖(p.eval w)⁻¹‖ := hmax (subset_closure hz)
  rw [frontier_ball z hr.ne'] at hw
  rw [norm_inv, norm_inv] at hi
  exact (hb w hw).not_ge ((inv_le_inv₀ (norm_pos_iff.mpr (hne z (ball_subset_closedBall hz)))
    (norm_pos_iff.mpr (hne w (sphere_subset_closedBall hw)))).mp hi)

private theorem completion_sphere {Z : ℂ → Prop} (D : Completion Z)
    (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∃ a : ℝ, 0 < a ∧ ∀ w ∈ sphere z r, a ≤ ‖D.H w‖ := by
  have ha : AnalyticOnNhd ℂ D.H Set.univ := fun w _ => D.entire.analyticAt w
  have he : ∀ᶠ w in 𝓝[≠] z, D.H w ≠ 0 := by
    by_contra hn
    have hf : ∃ᶠ w in 𝓝[≠] z, D.H w = 0 := hn
    have hzero := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ z) hf
    exact D.anchor_ne (hzero (Set.mem_univ (5/2 : ℂ)))
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  obtain ⟨r, hr, hsmall⟩ := exists_between (lt_min hR hε)
  obtain ⟨v, hv, hmin⟩ := (isCompact_sphere z r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) D.entire.continuous.norm.continuousOn
  have hv' : dist v z = r := mem_sphere.mp hv
  have hne : v ≠ z := dist_pos.mp (hv'.symm ▸ hr)
  have hpos : D.H v ≠ 0 := hball (hv'.trans_lt (lt_min_iff.mp hsmall).1) hne
  exact ⟨r, hr, (lt_min_iff.mp hsmall).2, ‖D.H v‖, norm_pos_iff.mpr hpos,
    fun _ hw => hmin hw⟩

/-- Local uniform convergence gives eventual root occurrence in each
fixed neighborhood. No multiplicity or shrinking-radius rate is asserted. -/
theorem persistent_of_local {Z : ℂ → Prop} {D : Completion Z} {E : EulerData}
    (h : TendstoLocallyUniformly (fun X : ℕ => fun w : ℂ => (E.poly X).eval w) D.H atTop) :
    ∀ z : ℂ, D.H z = 0 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ X : ℕ in atTop, ∃ w ∈ (E.poly X).roots, ‖w - z‖ < ε := by
  intro z hz ε hε
  obtain ⟨r, hr, hrε, a, ha, hmin⟩ := completion_sphere D z hε
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall z r)).mp h.tendstoLocallyUniformlyOn
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (a/2) (half_pos ha)] with X hX
  have hc : ‖(E.poly X).eval z‖ < a/2 := by
    simpa only [hz, dist_zero_left] using hX z (mem_closedBall_self hr.le)
  have hb (w : ℂ) (hw : w ∈ sphere z r) : ‖(E.poly X).eval z‖ < ‖(E.poly X).eval w‖ := by
    have hw' : ‖D.H w - (E.poly X).eval w‖ < a/2 := by
      simpa only [dist_eq_norm] using hX w (sphere_subset_closedBall hw)
    have hl := (norm_sub_norm_le (D.H w) ((E.poly X).eval w)).trans_lt hw'
    linarith only [hc, hl, hmin w hw]
  obtain ⟨w, hw, hdist⟩ := root_of_boundary (E.poly X) (E.poly_ne_zero X) hr hb
  exact ⟨w, hw, hdist.trans_lt hrε⟩

end Secondgen.Admission.OddURH.WX06

end
