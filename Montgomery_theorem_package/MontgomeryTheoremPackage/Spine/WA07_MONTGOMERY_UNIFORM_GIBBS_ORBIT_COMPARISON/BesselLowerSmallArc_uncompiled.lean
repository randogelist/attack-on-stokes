import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.BesselBounds_uncompiled
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
noncomputable section

open MeasureTheory Set intervalIntegral

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Small central arc used in the elementary lower bound for I0. -/
def besselSmallArcRadius (z : ℝ) : ℝ :=
  (Real.sqrt z)⁻¹

theorem besselSmallArcRadius_pos {z : ℝ} (hz : 0 < z) :
    0 < besselSmallArcRadius z := by
  unfold besselSmallArcRadius
  exact inv_pos.mpr (Real.sqrt_pos.2 hz)

theorem besselSmallArcRadius_le_one {z : ℝ} (hz : 1 ≤ z) :
    besselSmallArcRadius z ≤ 1 := by
  unfold besselSmallArcRadius
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hz)

/-- On the central arc, z*cos(theta) loses at most one half. -/
theorem besselSmallArc_phase_lower
    {z θ : ℝ} (hz : 1 ≤ z)
    (hθ : |θ| ≤ besselSmallArcRadius z) :
    z - 1 / 2 ≤ z * Real.cos θ := by
  have hzpos : 0 < z := zero_lt_one.trans_le hz
  have hsqrt : 0 < Real.sqrt z := Real.sqrt_pos.2 hzpos
  have hδnonneg : 0 ≤ besselSmallArcRadius z :=
    (besselSmallArcRadius_pos hzpos).le
  have hθsq :
      θ ^ 2 ≤ (besselSmallArcRadius z) ^ 2 :=
    sq_le_sq.2 (by simpa [abs_of_nonneg hδnonneg] using hθ)
  have hδsq :
      (besselSmallArcRadius z) ^ 2 = 1 / z := by
    unfold besselSmallArcRadius
    rw [inv_pow, Real.sq_sqrt hzpos.le]
    field_simp [hzpos.ne']
  have hcos := Real.one_sub_sq_div_two_le_cos θ
  have hθz : θ ^ 2 ≤ 1 / z := by simpa [hδsq] using hθsq
  have hmul :
      z * (1 - θ ^ 2 / 2) ≥ z - 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hθz hzpos.le
    field_simp [hzpos.ne'] at this ⊢
    nlinarith
  exact hmul.trans (mul_le_mul_of_nonneg_left hcos hzpos.le)

/-- Pointwise lower bound for the symmetric Bessel integrand on the small arc. -/
theorem besselSmallArc_integrand_lower
    {z θ : ℝ} (hz : 1 ≤ z)
    (hθ : |θ| ≤ besselSmallArcRadius z) :
    Real.exp (z - 1 / 2) / 2 ≤
      Real.cosh (z * Real.cos θ) := by
  have hphase := besselSmallArc_phase_lower hz hθ
  rw [Real.cosh_eq]
  have hexp :
      Real.exp (z - 1 / 2) ≤ Real.exp (z * Real.cos θ) :=
    Real.exp_le_exp.mpr hphase
  have hneg : 0 ≤ Real.exp (-(z * Real.cos θ)) :=
    (Real.exp_pos _).le
  linarith

/--
Explicit large-z lower bound

  I0(z) >= exp(z-1/2)/(2*pi*sqrt(z)),  z>=1.

The proof uses only positivity, interval monotonicity and the central arc of
width 2/sqrt(z).
-/
theorem modifiedBesselI0_large_lower
    {z : ℝ} (hz : 1 ≤ z) :
    Real.exp (z - 1 / 2) /
        (2 * Real.pi * Real.sqrt z) ≤
      modifiedBesselI0 z := by
  let δ := besselSmallArcRadius z
  have hzpos : 0 < z := zero_lt_one.trans_le hz
  have hδpos : 0 < δ := besselSmallArcRadius_pos hzpos
  have hδ1 : δ ≤ 1 := besselSmallArcRadius_le_one hz
  have hδpi : δ ≤ Real.pi := hδ1.trans (by linarith [Real.pi_gt_three])
  have hfullInt :
      IntervalIntegrable
        (fun θ : ℝ => Real.cosh (z * Real.cos θ))
        volume (-Real.pi) Real.pi := by
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hnonneg :
      0 ≤ᵐ[volume.restrict (Ioc (-Real.pi) Real.pi)]
        (fun θ : ℝ => Real.cosh (z * Real.cos θ)) := by
    exact Filter.Eventually.of_forall fun θ => (Real.cosh_pos _).le
  have hcenter_le_full :
      (∫ θ in (-δ)..δ, Real.cosh (z * Real.cos θ)) ≤
        ∫ θ in (-Real.pi)..Real.pi, Real.cosh (z * Real.cos θ) := by
    exact integral_mono_interval
      (by linarith) (by linarith) hδpi hnonneg hfullInt
  have hcenterInt :
      IntervalIntegrable
        (fun θ : ℝ => Real.cosh (z * Real.cos θ))
        volume (-δ) δ := by
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hconstInt :
      IntervalIntegrable
        (fun _ : ℝ => Real.exp (z - 1 / 2) / 2)
        volume (-δ) δ := intervalIntegrable_const
  have hconst_le_center :
      (∫ _θ in (-δ)..δ, Real.exp (z - 1 / 2) / 2) ≤
        ∫ θ in (-δ)..δ, Real.cosh (z * Real.cos θ) := by
    apply integral_mono_on (by linarith) hconstInt hcenterInt
    intro θ hθ
    have habs : |θ| ≤ δ := by
      rw [abs_le]
      exact ⟨hθ.1, hθ.2⟩
    exact besselSmallArc_integrand_lower hz habs
  have hconstEval :
      (∫ _θ in (-δ)..δ, Real.exp (z - 1 / 2) / 2) =
        δ * Real.exp (z - 1 / 2) := by
    simp
    ring
  have havg :
      modifiedBesselI0 z =
        (∫ θ in (-Real.pi)..Real.pi,
          Real.cosh (z * Real.cos θ)) / (2 * Real.pi) := by
    rw [modifiedBesselI0, interval_average_eq_div]
    ring_nf
  have hden : 0 < 2 * Real.pi := by positivity
  have hδ :
      δ = 1 / Real.sqrt z := by
    unfold δ besselSmallArcRadius
    rw [one_div]
  rw [havg, ← hδ]
  apply (div_le_div_iff₀ hden).2
  rw [← hconstEval]
  exact hconst_le_center.trans hcenter_le_full

/-- Explicit universal constant for the logarithmic large-z lower bound. -/
def linearBesselConstant : ℝ :=
  3 / 2 + Real.log (2 * Real.pi)

theorem linearBesselConstant_nonneg :
    0 ≤ linearBesselConstant := by
  unfold linearBesselConstant
  have h2pi : 1 < 2 * Real.pi := by
    nlinarith [Real.pi_gt_three]
  have hlog : 0 < Real.log (2 * Real.pi) := Real.log_pos h2pi
  linarith

/--
The scalar large-z Bessel lower target is theoremic with the explicit constant
3/2 + log(2*pi).
-/
theorem linearBesselLower : LinearBesselLower := by
  refine ⟨linearBesselConstant, linearBesselConstant_nonneg, ?_⟩
  intro z hz
  by_cases hz1 : z ≤ 1
  · have hlogI : 0 ≤ Real.log (modifiedBesselI0 z) :=
      Real.log_nonneg (modifiedBesselI0_ge_one z)
    have hlog1 : 0 ≤ Real.log (1 + z) := by
      apply Real.log_nonneg
      linarith
    have hC1 : 1 ≤ linearBesselConstant := by
      unfold linearBesselConstant
      have h2pi : 1 < 2 * Real.pi := by
        nlinarith [Real.pi_gt_three]
      have hlog : 0 < Real.log (2 * Real.pi) := Real.log_pos h2pi
      linarith
    have hcost :
        z ≤ linearBesselConstant * (1 + Real.log (1 + z)) := by
      calc
        z ≤ 1 := hz1
        _ ≤ linearBesselConstant := hC1
        _ ≤ linearBesselConstant * (1 + Real.log (1 + z)) := by
          nlinarith [linearBesselConstant_nonneg, hlog1]
    linarith
  · have h1z : 1 ≤ z := le_of_not_ge hz1
    have hlower := modifiedBesselI0_large_lower h1z
    have hrhspos :
        0 < Real.exp (z - 1 / 2) /
          (2 * Real.pi * Real.sqrt z) := by
      positivity
    have hlogmono :
        Real.log
            (Real.exp (z - 1 / 2) /
              (2 * Real.pi * Real.sqrt z))
          ≤ Real.log (modifiedBesselI0 z) :=
      (Real.log_le_log_iff hrhspos (modifiedBesselI0_pos z)).2 hlower
    have hzpos : 0 < z := zero_lt_one.trans_le h1z
    have hlogz :
        Real.log z ≤ Real.log (1 + z) :=
      Real.log_le_log hzpos (by linarith)
    have hlogone : 0 ≤ Real.log (1 + z) :=
      Real.log_nonneg (by linarith)
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hsqrt : 0 < Real.sqrt z := Real.sqrt_pos.2 hzpos
    have hformula :
        Real.log
            (Real.exp (z - 1 / 2) /
              (2 * Real.pi * Real.sqrt z))
          =
        z - 1 / 2 - Real.log (2 * Real.pi) -
          (1 / 2) * Real.log z := by
      rw [Real.log_div (Real.exp_ne_zero _) (mul_ne_zero h2pi.ne' hsqrt.ne'),
        Real.log_exp, Real.log_mul h2pi.ne' hsqrt.ne',
        Real.log_sqrt hzpos]
      ring
    rw [hformula] at hlogmono
    have hcost :
        1 / 2 + Real.log (2 * Real.pi) +
            (1 / 2) * Real.log z
          ≤ linearBesselConstant * (1 + Real.log (1 + z)) := by
      unfold linearBesselConstant
      have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := by
        apply Real.log_nonneg
        nlinarith [Real.pi_gt_three]
      nlinarith
    linarith

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
