import XRegular.StrongMeasuremanBudget
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Real payment along the canonical spherical Galerkin solution. The action
uses the native closed window. For the calculus argument, extend the rate
constantly to negative times and use the interval integral on forward time.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open AttackOnStokes.XRegular MethbokeAddon.EhrenfestObstruction
open scoped ENNReal Interval Topology

namespace T3Liouville
noncomputable section

def paid (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ) (T : ℝ) : ℝ :=
  (action (torusDensity ν hν a) T n).toReal

variable (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ)

theorem ofReal_paid (T : ℝ) (hT : 0 ≤ T) :
    ENNReal.ofReal (paid ν hν a n T) = action (torusDensity ν hν a) T n :=
  ENNReal.ofReal_toReal (T3_CUTOFF_ACTION_LT_TOP ν hν a T hT n).ne

private def paymentRate (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ) (t : ℝ) : ℝ :=
  canonicalD ν hν a n (max t 0) ^ 2 / ν ^ 3

private theorem paymentRate_continuous : Continuous (paymentRate ν hν a n) := by
  have hc : Continuous (fun t : ℝ => canonicalD ν hν a n (max t 0)) :=
    (canonicalD_continuousOn ν hν a n).comp_continuous (f := fun t : ℝ => max t 0)
      (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  exact (hc.pow 2).div_const (ν ^ 3)

private theorem paid_eq_integral (T : ℝ) (hT : 0 ≤ T) :
    paid ν hν a n T = ∫ s in (0 : ℝ)..T, paymentRate ν hν a n s := by
  have hmeas : AEStronglyMeasurable (paymentRate ν hν a n)
      (volume.restrict (Icc 0 T)) :=
    (paymentRate_continuous ν hν a n).aestronglyMeasurable
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc 0 T)] paymentRate ν hν a n :=
    Eventually.of_forall fun s =>
      div_nonneg (sq_nonneg (canonicalD ν hν a n (max s 0))) (pow_nonneg hν.le 3)
  have heq : action (torusDensity ν hν a) T n =
      ∫⁻ s in Icc (0 : ℝ) T, ENNReal.ofReal (paymentRate ν hν a n s) := by
    unfold action
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [torusDensity, paymentRate, max_eq_left hs.1]
  unfold paid
  rw [heq, ← integral_eq_lintegral_of_nonneg_ae hnonneg hmeas,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hT]

theorem paid_zero : paid ν hν a n 0 = 0 := by
  rw [paid_eq_integral ν hν a n 0 le_rfl, intervalIntegral.integral_same]

theorem paid_continuous : ContinuousOn (paid ν hν a n) (Ici 0) := by
  have hc : Continuous (fun T : ℝ => ∫ s in (0 : ℝ)..T, paymentRate ν hν a n s) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((paymentRate_continuous ν hν a n).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
  exact hc.continuousOn.congr fun T hT => paid_eq_integral ν hν a n T hT

theorem paid_deriv (t : ℝ) (ht : 0 < t) :
    HasDerivAt (paid ν hν a n) (canonicalD ν hν a n t ^ 2 / ν ^ 3) t := by
  have hd : HasDerivAt (paid ν hν a n) (paymentRate ν hν a n t) t := by
    apply ((paymentRate_continuous ν hν a n).integral_hasStrictDerivAt 0 t).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Ici_mem_nhds ht] with T hT
    exact paid_eq_integral ν hν a n T hT
  simpa only [paymentRate, max_eq_left ht.le] using hd

end
end T3Liouville
