import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Jets
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# WX-05. Removing a pole before passing to the sampling limit

At a point of order n use r = (z - z₀)^n. The denominator of the
difference of logarithmic derivatives, divided by r², tends to the
square of a nonzero analytic unit. This also handles n = 0.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology

theorem quotient_identity (a b a' b' r : ℂ) (hr : r ≠ 0)
    (hd : (b/r)^2 + (a-b)/r^2 * b ≠ 0) :
    ((a'-b')/r^2 * b - b' * ((a-b)/r^2)) / ((b/r)^2 + (a-b)/r^2 * b) =
      a'/a - b'/b := by
  have he : (b/r)^2 + (a-b)/r^2 * b = a*b/r^2 := by
    rw [div_pow]
    ring
  rw [he] at hd ⊢
  have ha : a ≠ 0 := by
    intro hz
    simp [hz] at hd
  have hb : b ≠ 0 := by
    intro hz
    simp [hz] at hd
  field_simp <;> ring

namespace EulerMatch

variable {H : StripLFamily} {m : H.Object} (A : EulerMatch H m)

def orderAt (t : ℝ) : ℕ := analyticOrderNatAt A.U (axisPoint t)

theorem factor_at (t : ℝ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (axisPoint t) ∧ g (axisPoint t) ≠ 0 ∧
      A.U =ᶠ[𝓝 (axisPoint t)] fun z => (z - axisPoint t)^A.orderAt t * g z := by
  obtain ⟨p, hp, hn⟩ := H.nonzero m
  have ha := A.identify.analytic
  have hne : A.U p ≠ 0 := fun h => hn ((A.identify.zero_iff hp).mp h)
  have hz : analyticOrderAt A.U p ≠ ⊤ := by
    rw [(ha p hp).analyticOrderAt_eq_zero.mpr hne]
    simp
  have hf := ha.analyticOrderAt_ne_top_of_isPreconnected strip_preconnected hp (axis_mem t) hz
  simpa only [smul_eq_mul, orderAt] using (ha _ (axis_mem t)).analyticOrderAt_ne_top.mp hf

theorem unit_limit (t : ℝ) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun z => A.U z / (z - axisPoint t)^A.orderAt t)
      (𝓝[≠] axisPoint t) (𝓝 c) := by
  obtain ⟨g, hg, hn, he⟩ := A.factor_at t
  refine ⟨g (axisPoint t), hn, (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds he] with z hz hez
  have hd : (z - axisPoint t)^A.orderAt t ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
  rw [hez, mul_div_cancel_left₀ _ hd]

theorem regular_limit (t : ℝ) :
    ∃ c : ℂ, Tendsto (fun z => logDeriv A.U z -
        (A.orderAt t : ℂ) * (z - axisPoint t)⁻¹)
      (𝓝[≠] axisPoint t) (𝓝 c) := by
  obtain ⟨g, hg, hn, he⟩ := A.factor_at t
  have hc : ContinuousAt (logDeriv g) (axisPoint t) :=
    hg.deriv.continuousAt.div hg.continuousAt hn
  refine ⟨logDeriv g (axisPoint t), (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (logDeriv_congr_nhds he),
    mem_nhdsWithin_of_mem_nhds hg.eventually_analyticAt,
    mem_nhdsWithin_of_mem_nhds (hg.continuousAt.tendsto.eventually_ne hn)] with z hz hez hgz hne
  have hd : (z - axisPoint t)^A.orderAt t ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
  have hdiff : DifferentiableAt ℂ (fun w : ℂ => w - axisPoint t) z := by fun_prop
  have hl : logDeriv (fun w : ℂ => w - axisPoint t) z = (z - axisPoint t)⁻¹ := by
    rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
  rw [hez, logDeriv_mul (f := fun w => (w - axisPoint t)^A.orderAt t) (g := g)
    z hd hne (hdiff.pow _) hgz.differentiableAt, logDeriv_fun_pow hdiff, hl,
    add_sub_cancel_left]

theorem slope_error (hj : A.GeometricJets) {a : ℕ → ℝ} (ha : IsSide a) (t : ℝ) :
    Tendsto (fun p : ℕ × ℝ => A.data.slope p.1 (side a p) - logDeriv A.U (side a p))
      (nearHeight t) (𝓝 0) := by
  obtain ⟨c, hc, hunit⟩ := A.unit_limit t
  have hv := A.scaled_error hj ha t (A.orderAt t)
    (fun p => A.data.approx p.1 (side a p) - A.U (side a p))
    (fun _ => le_add_of_nonneg_right (norm_nonneg _))
  have hd := A.scaled_error hj ha t (A.orderAt t)
    (fun p => deriv (A.data.approx p.1) (side a p) - deriv A.U (side a p))
    (fun _ => le_add_of_nonneg_left (norm_nonneg _))
  have hu := A.identify.analytic _ (axis_mem t)
  have h := hu.continuousAt.tendsto.comp (ha.sample t)
  have h' := hu.deriv.continuousAt.tendsto.comp (ha.sample t)
  have hden := ((hunit.comp (ha.punctured t)).pow 2).add (hv.mul h)
  rw [zero_mul, add_zero] at hden
  have hnum := (hd.mul h).sub (h'.mul hv)
  rw [zero_mul, mul_zero, sub_zero] at hnum
  have hne := pow_ne_zero 2 hc
  have hq := hnum.div hden hne
  rw [zero_div] at hq
  refine hq.congr' ?_
  filter_upwards [hden.eventually_ne hne] with p hp
  exact quotient_identity (A.data.approx p.1 (side a p)) (A.U (side a p))
    (deriv (A.data.approx p.1) (side a p)) (deriv A.U (side a p))
    ((side a p - axisPoint t)^A.orderAt t)
    (pow_ne_zero _ (sub_ne_zero.mpr (ha.away t p))) hp

/-- The same regular part c works on both sides, even with a moving
ordinate. It is determined by the unit in U at the fixed point. -/
theorem removed_slope (hj : A.GeometricJets) (t : ℝ) :
    ∃ c : ℂ, ∀ a : ℕ → ℝ, IsSide a →
      Tendsto (fun p : ℕ × ℝ => A.data.slope p.1 (side a p) -
        (A.orderAt t : ℂ) * (side a p - axisPoint t)⁻¹) (nearHeight t) (𝓝 c) := by
  obtain ⟨c, hc⟩ := A.regular_limit t
  refine ⟨c, fun a ha => ?_⟩
  have h := (A.slope_error hj ha t).add (hc.comp (ha.punctured t))
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun p => ?_)
  exact sub_add_sub_cancel _ _ _

end EulerMatch

end Secondgen.Admission.OddURH.WX05

end
