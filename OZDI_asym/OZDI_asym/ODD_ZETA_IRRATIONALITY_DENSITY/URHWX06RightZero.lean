import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Even
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.ChangeOrigin

/-! Zero exclusion on an open right half-plane and at a real abscissa. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter
open scoped Topology

def rightOf (a : ℝ) : Set ℂ := {t | a < t.re}

theorem rightOpen (a : ℝ) : IsOpen (rightOf a) :=
  isOpen_lt continuous_const Complex.continuous_re

theorem rightConnected (a : ℝ) : IsPreconnected (rightOf a) := by
  have hc : Convex ℝ (rightOf a) :=
    convex_halfSpace_gt (f := Complex.re) (.mk Complex.add_re Complex.smul_re) a
  exact hc.isPreconnected

private theorem right_four : (4 : ℂ) ∈ rightOf (3/2) := by
  norm_num [rightOf]

private theorem nonzero_germ {H : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ H (rightOf (3/2))) (h4 : H 4 ≠ 0)
    {t : ℂ} (ht : t ∈ rightOf (3/2)) : ¬ ∀ᶠ z in 𝓝 t, H z = 0 := by
  intro hz
  have hall := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (rightConnected _) ht hz
  exact h4 (hall right_four)

/-- The order argument for the analytic ODE works with any nonzero base
value in this half-plane. Here the base point is the real number four. -/
theorem rightODE_zeroFree {H G : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ H (rightOf (3/2)))
    (hg : AnalyticOnNhd ℂ G (rightOf (3/2))) (h4 : H 4 ≠ 0)
    (ode : Set.EqOn (deriv H) (H * G) (rightOf (3/2))) :
    ∀ t ∈ rightOf (3/2), H t ≠ 0 := by
  intro t ht hz
  have hfinite : analyticOrderAt H t ≠ ⊤ :=
    fun h => nonzero_germ hh h4 ht (analyticOrderAt_eq_top.mp h)
  have he : deriv H =ᶠ[𝓝 t] H * G := by
    filter_upwards [(rightOpen _).mem_nhds ht] with z hZ
    exact ode hZ
  have hle : analyticOrderAt H t ≤ analyticOrderAt (deriv H) t := by
    rw [analyticOrderAt_congr he, analyticOrderAt_mul (hh t ht) (hg t ht)]
    exact le_self_add
  have heq : analyticOrderAt (deriv H) t + 1 = analyticOrderAt H t := by
    simpa [hz] using (hh t ht).analyticOrderAt_deriv_add_one
  have hd : analyticOrderAt (deriv H) t ≠ ⊤ := by
    intro htop
    apply hfinite
    rw [← heq, htop]
    simp
  have hlt : analyticOrderAt (deriv H) t < analyticOrderAt H t := by
    rw [← heq]
    exact (ENat.lt_add_one_iff hd).2 le_rfl
  exact (not_lt_of_ge hle) hlt

/-- Cancel the order-m factor and the nonvanishing analytic unit in a
differentiated zero of order m+1. -/
private theorem cancel_power (m : ℕ) {t u p A Z : ℂ} (ht : t ≠ 0) (hu : u ≠ 0)
    (he : ((m + 1 : ℕ) : ℂ) * t ^ m * u + t ^ (m+1) * p =
      t ^ (m+1) * u * (A - Z)) :
    ((m + 1 : ℕ) : ℂ) = t * (A - p / u - Z) := by
  have hc : ((m + 1 : ℕ) : ℂ) * u + t * p = t * u * (A - Z) := by
    apply mul_left_cancel₀ (pow_ne_zero m ht)
    rw [pow_succ] at he
    calc
      _ = ((m + 1 : ℕ) : ℂ) * t ^ m * u + t ^ m * t * p := by ring
      _ = t ^ m * t * u * (A - Z) := he
      _ = _ := by ring
  apply mul_right_cancel₀ hu
  calc
    _ = t * u * (A - Z) - t * p := eq_sub_of_add_eq hc
    _ = _ := by
      rw [mul_assoc t (A - p / u - Z) u, sub_mul (A - p / u) Z u,
        sub_mul A (p / u) u, div_mul_cancel₀ _ hu]
      ring

private theorem real_approach (b : ℝ) :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] b) (𝓝 (b : ℂ)) :=
  (Complex.continuous_ofReal.continuousAt (x := b)).tendsto.mono_left nhdsWithin_le_nhds

private theorem boundary_order_le {H G Q g : ℂ → ℂ} {b : ℝ} (m : ℕ)
    (ha : AnalyticAt ℂ g (b : ℂ)) (hu : g b ≠ 0)
    (hf : H =ᶠ[𝓝 (b : ℂ)] (fun z => (z - (b : ℂ)) ^ (m+1) * g z))
    (hq : ∀ x : ℝ, b < x → 0 ≤ (Q x).re)
    (ode : ∀ x : ℝ, b < x → deriv H x = H x * (G x - Q x)) :
    ∀ᶠ x : ℝ in 𝓝[>] b,
      ((m + 1 : ℕ) : ℝ) ≤ (x - b) * (G x - deriv g x / g x).re := by
  have ht := real_approach b
  have hr : ∀ᶠ x : ℝ in 𝓝[>] b, b < x := self_mem_nhdsWithin
  filter_upwards [hr, ht.eventually ha.eventually_analyticAt,
    ht.eventually (ha.continuousAt.eventually_ne hu),
    ht.eventually hf.eventuallyEq_nhds] with x hx hax hux hfx
  have hd : HasDerivAt (fun z : ℂ => (z - (b : ℂ)) ^ (m+1) * g z)
      (((m + 1 : ℕ) : ℂ) * ((x : ℂ) - b) ^ m * g x +
        ((x : ℂ) - b) ^ (m+1) * deriv g x) (x : ℂ) := by
    have hl := (hasDerivAt_id' (x : ℂ)).sub_const (b : ℂ)
    simpa only [Pi.pow_apply, Nat.add_sub_cancel, mul_one] using!
      (hl.pow (m+1)).mul hax.differentiableAt.hasDerivAt
  have h := ode x hx
  rw [(hd.congr_of_eventuallyEq hfx).deriv, hfx.eq_of_nhds] at h
  have hn : (x : ℂ) - b ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hx.ne')
  have he := congrArg Complex.re
    (cancel_power m (p := deriv g x) (A := G x) (Z := Q x) hn hux h)
  rw [Complex.natCast_re, ← Complex.ofReal_sub, Complex.re_ofReal_mul,
    Complex.sub_re (G x - deriv g x / g x) (Q x)] at he
  rw [he]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (hq x hx)) (sub_nonneg.mpr hx.le)

/-- A zero would give a positive order bounded by a quantity tending to
zero from the right. Only the real part of the one-sided term is used. -/
theorem rightBoundary {H G Q : ℂ → ℂ} {b : ℝ} (hb : 3/2 < b)
    (hh : AnalyticOnNhd ℂ H (rightOf (3/2))) (h4 : H 4 ≠ 0)
    (hg : AnalyticAt ℂ G b) (hq : ∀ x : ℝ, b < x → 0 ≤ (Q x).re)
    (ode : ∀ x : ℝ, b < x → deriv H x = H x * (G x - Q x)) : H b ≠ 0 := by
  intro hz
  have ht : (b : ℂ) ∈ rightOf (3/2) := hb
  obtain ⟨j, g, ha, hu, hf⟩ :=
    (hh _ ht).exists_eventuallyEq_pow_smul_nonzero_iff.mpr (nonzero_germ hh h4 ht)
  simp only [smul_eq_mul] at hf
  cases j with
  | zero =>
    apply hu
    simpa [hz] using hf.self_of_nhds.symm
  | succ m =>
    have hle := boundary_order_le (H := H) (G := G) (Q := Q) m ha hu hf hq ode
    have hL : AnalyticAt ℂ (fun z => G z - deriv g z / g z) (b : ℂ) :=
      hg.sub (ha.deriv.div ha hu)
    have hcont : Tendsto (fun x : ℝ => (G x - deriv g x / g x).re)
        (𝓝[>] b) (𝓝 (G b - deriv g b / g b).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp
        (hL.continuousAt.tendsto.comp (real_approach b))
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] b) (𝓝 b) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hsub : Tendsto (fun x : ℝ => x - b) (𝓝[>] b) (𝓝 (b - b)) :=
      hid.sub tendsto_const_nhds
    have hlim : Tendsto (fun x : ℝ => (x - b) * (G x - deriv g x / g x).re)
        (𝓝[>] b) (𝓝 0) := by
      simpa only [sub_self, zero_mul] using hsub.mul hcont
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨x, hge, hlt⟩ := (hle.and (hlim.eventually (gt_mem_nhds hpos))).exists
    exact (not_lt_of_ge hge) hlt

#print axioms rightOpen
#print axioms rightConnected
#print axioms rightODE_zeroFree
#print axioms rightBoundary

#print axioms right_four
#print axioms nonzero_germ
#print axioms cancel_power
#print axioms real_approach
#print axioms boundary_order_le

end Secondgen.Admission.OddURH.WX06

end
