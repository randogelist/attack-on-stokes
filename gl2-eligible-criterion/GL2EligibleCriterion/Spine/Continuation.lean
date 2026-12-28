import GL2EligibleCriterion.Spine.Germ

/-!
BX09. Propagate a far-right Euler identity to the half-plane of
analyticity of its series. Comparing orders in the differential equation
also rules out zeros there, before dividing by the L-function.
-/
set_option autoImplicit false
noncomputable section

namespace GL2RankinSelbergProducts.Forward

open Filter
open scoped Topology

/-- A nontrivial analytic germ solving −L′ = G L cannot vanish at the
center. At a zero differentiation lowers the finite order by one, while
multiplying by G cannot lower it. -/
private theorem ode_nonzero {L G : ℂ → ℂ} {s : ℂ}
    (hL : AnalyticAt ℂ L s) (hG : AnalyticAt ℂ G s)
    (hfin : analyticOrderAt L s ≠ ⊤)
    (he : -(deriv L) =ᶠ[𝓝 s] G * L) : L s ≠ 0 := by
  intro hz
  have hd : analyticOrderAt (deriv L) s + 1 = analyticOrderAt L s := by
    simpa only [hz, sub_zero] using hL.analyticOrderAt_deriv_add_one
  have hlt : analyticOrderAt (deriv L) s < analyticOrderAt L s :=
    (ENat.add_one_le_iff' hfin).mp hd.le
  have hmul := analyticOrderAt_congr he
  rw [analyticOrderAt_neg, analyticOrderAt_mul hG hL] at hmul
  rw [hmul] at hlt
  exact hlt.not_ge le_add_self

/-- The far-right identity is needed only on some open half-plane.
The series G and L itself must be analytic throughout Re s > 1. -/
theorem continue_log {L G : ℂ → ℂ}
    (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 < s.re})
    (hG : AnalyticOnNhd ℂ G {s : ℂ | 1 < s.re}) {c : ℝ}
    (hfar : ∀ s : ℂ, c < s.re → L s ≠ 0 ∧ negLog L s = G s) :
    ∀ s : ℂ, 1 < s.re → L s ≠ 0 ∧ negLog L s = G s := by
  let w : ℂ := ((max 1 c + 1 : ℝ) : ℂ)
  have hw : w ∈ {s : ℂ | 1 < s.re} := by
    change 1 < w.re
    simp only [w, Complex.ofReal_re]
    linarith [le_max_left (1 : ℝ) c]
  have hwc : c < w.re := by
    simp only [w, Complex.ofReal_re]
    linarith [le_max_right (1 : ℝ) c]
  have hopen (r : ℝ) : IsOpen {s : ℂ | r < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {s : ℂ | 1 < s.re} :=
    ((convex_Ioi (𝕜 := ℝ) (1 : ℝ)).linear_preimage Complex.reLm).isPreconnected
  have he : -(deriv L) =ᶠ[𝓝 w] G * L := by
    have hright : ∀ᶠ z in 𝓝 w, c < z.re := (hopen c).mem_nhds hwc
    filter_upwards [hright] with z hz
    obtain ⟨hne, heq⟩ := hfar z hz
    unfold negLog at heq
    change -(deriv L z) = G z * L z
    exact (div_eq_iff hne).mp heq
  have hprod : AnalyticOnNhd ℂ (G * L) {s : ℂ | 1 < s.re} := hG.mul hL
  have hode := hL.deriv.neg.eqOn_of_preconnected_of_eventuallyEq hprod hconn hw he
  have hwfin : analyticOrderAt L w ≠ ⊤ := by
    rw [(hL w hw).analyticOrderAt_eq_zero.mpr (hfar w hwc).1]
    exact ENat.zero_ne_top
  intro s hs
  have hs' : s ∈ {z : ℂ | 1 < z.re} := hs
  have hlocal : -(deriv L) =ᶠ[𝓝 s] G * L := by
    filter_upwards [(hopen 1).mem_nhds hs'] with z hz
    exact hode hz
  have hfin := hL.analyticOrderAt_ne_top_of_isPreconnected hconn hw hs' hwfin
  have hne := ode_nonzero (hL s hs') (hG s hs') hfin hlocal
  refine ⟨hne, ?_⟩
  unfold negLog
  exact (div_eq_iff hne).mpr hlocal.eq_of_nhds

end GL2RankinSelbergProducts.Forward
end
