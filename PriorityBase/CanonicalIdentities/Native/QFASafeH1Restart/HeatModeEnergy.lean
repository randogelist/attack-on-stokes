import QFASafeH1Restart.DuhamelContinuity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

set_option autoImplicit false

namespace MethbokeAddon.QuasiFeffermanA

open Set MeasureTheory
open scoped ContDiff Topology

/-- One real component of a forced Fourier heat mode with damping rate k. -/
noncomputable def forcedHeatMode (k a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-k*t) * a + ∫ s in (0 : ℝ)..t, Real.exp (-k*(t-s)) * f s

theorem wholeSpaceHeatFactor_eq_mode (ν t : ℝ) (ξ : Space) :
    wholeSpaceHeatFactor ν t ξ = Real.exp (-(4 * Real.pi^2 * ν * ‖ξ‖^2) * t) := by
  unfold wholeSpaceHeatFactor
  congr 1
  ring

private theorem forcedHeatMode_factor (k a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    forcedHeatMode k a f t =
      Real.exp (-k*t) * (a + ∫ s in (0 : ℝ)..t, Real.exp (k*s) * f s) := by
  rw [forcedHeatMode, mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  have he : Real.exp (-k*(t-s)) = Real.exp (-k*t) * Real.exp (k*s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [he, mul_assoc]

/-- An integrable forcing gives an absolutely continuous mode satisfying the
forced heat equation almost everywhere on the whole closed window. -/
theorem forcedHeatMode_evolution {T : ℝ} (k a : ℝ) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 T) :
    let v := forcedHeatMode k a f
    AbsolutelyContinuousOnInterval v 0 T ∧
      ∀ᵐ t : ℝ, t ∈ uIcc 0 T → HasDerivAt v (f t - k*v t) t := by
  let m := fun t : ℝ => Real.exp (-k*t)
  let F := fun t : ℝ => Real.exp (k*t) * f t
  let P := fun t => a + ∫ s in (0 : ℝ)..t, F s
  have hi : IntervalIntegrable F volume 0 T := hf.continuousOn_mul (by fun_prop)
  have he : forcedHeatMode k a f = m * P := funext (forcedHeatMode_factor k a f)
  have hm : ContDiff ℝ 1 m := by dsimp [m]; fun_prop
  have hp : AbsolutelyContinuousOnInterval P 0 T :=
    (show ContDiffOn ℝ 1 (fun _ : ℝ => a) (uIcc 0 T) from contDiffOn_const).absolutelyContinuousOnInterval.add
      (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)
  dsimp only
  rw [he]
  refine ⟨hm.contDiffOn.absolutelyContinuousOnInterval.mul hp, ?_⟩
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht htI
  have dP : HasDerivAt P (F t) t := (ht htI 0 left_mem_uIcc).const_add a
  have dm : HasDerivAt m (m t * (-k)) t := by
    simpa [m] using ((hasDerivAt_id t).const_mul (-k)).exp
  have h1 : m t * Real.exp (k*t) = 1 := by
    rw [show m t = Real.exp (-k*t) from rfl, ← Real.exp_add]
    simp
  apply (dm.mul dP).congr_deriv
  change (m t * (-k)) * P t + m t * (Real.exp (k*t) * f t) = f t - k * (m t * P t)
  rw [← mul_assoc (m t) (Real.exp (k*t)), h1, one_mul]
  ring

/-- Exact energy and dissipated energy from the literal Duhamel formula,
including the undamped zero-frequency mode. -/
theorem forcedHeatMode_energy {T : ℝ} (k a : ℝ) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 T) :
    let v := forcedHeatMode k a f
    v T ^ 2 + (2*k) * (∫ t in (0 : ℝ)..T, v t ^ 2) =
      a ^ 2 + 2 * ∫ t in (0 : ℝ)..T, f t * v t := by
  let v := forcedHeatMode k a f
  obtain ⟨hv, hD⟩ := forcedHeatMode_evolution k a f hf
  have hwork : IntervalIntegrable (fun t => f t * v t) volume 0 T :=
    hf.mul_continuousOn hv.continuousOn
  have hsquare : IntervalIntegrable (fun t => v t^2) volume 0 T :=
    (hv.continuousOn.pow 2).intervalIntegrable
  have hE := hv.integral_deriv_mul_eq_sub hv
  change (∫ t in (0 : ℝ)..T, deriv v t * v t + v t * deriv v t) = v T * v T - v 0 * v 0 at hE
  have hterms : (∫ t in (0 : ℝ)..T, deriv v t * v t + v t * deriv v t) =
      ∫ t in (0 : ℝ)..T, 2 * (f t * v t) - (2*k) * v t^2 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hD] with t ht htm
    have dh : deriv v t = f t - k*v t := (ht (uIoc_subset_uIcc htm)).deriv
    rw [dh]
    ring
  rw [hterms, intervalIntegral.integral_sub (hwork.const_mul 2) (hsquare.const_mul (2*k)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show v 0 = a by simp [v, forcedHeatMode]] at hE
  change v T ^ 2 + _ = _
  linarith only [hE, show v T * v T = v T^2 by ring, show a*a = a^2 by ring]

/-- The squared damping multiplier is controlled by one derivative of the
initial energy and the L² forcing, with constant one at every frequency. -/
theorem forcedHeatMode_dissipation {T : ℝ} (hT : 0 ≤ T) (k a : ℝ) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 T) (hf₂ : IntervalIntegrable (fun t => f t^2) volume 0 T) :
    let v := forcedHeatMode k a f
    k * v T^2 + k^2 * (∫ t in (0 : ℝ)..T, v t^2) ≤ k * a^2 + ∫ t in (0 : ℝ)..T, f t^2 := by
  let v := forcedHeatMode k a f
  have hv := (forcedHeatMode_evolution k a f hf).1.continuousOn
  have hwork : IntervalIntegrable (fun t => f t*v t) volume 0 T := hf.mul_continuousOn hv
  have hv₂ : IntervalIntegrable (fun t => v t^2) volume 0 T := (hv.pow 2).intervalIntegrable
  have hy := intervalIntegral.integral_mono_on hT (hwork.const_mul (2*k)) (hf₂.add (hv₂.const_mul (k^2)))
    (fun t _ => show 2*k*(f t*v t) ≤ f t^2 + k^2*v t^2 by nlinarith only [sq_nonneg (f t - k*v t)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hf₂ (hv₂.const_mul (k^2)),
    intervalIntegral.integral_const_mul] at hy
  have he := forcedHeatMode_energy k a f hf
  change v T ^ 2 + (2*k) * (∫ t in (0 : ℝ)..T, v t ^ 2) = a^2 + 2 * ∫ t in (0 : ℝ)..T, f t * v t at he
  change k * v T^2 + _ ≤ _
  nlinarith only [hy, congrArg (fun x : ℝ => k*x) he]

end MethbokeAddon.QuasiFeffermanA
