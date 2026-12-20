import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuing a scalar coefficient series past the unit circle

It suffices to identify the series in a neighborhood of zero. Uniqueness
identifies its coefficients with those of the Cauchy expansion on the
larger disk, so the series converges at one.
-/

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology NNReal ENNReal

namespace AttackOnTPC.RHTPC

def UnitContinuation (c : ℕ → ℂ) : Prop :=
  ∃ (f : ℂ → ℂ) (R : ℝ≥0), 1 < R ∧
    DifferentiableOn ℂ f (Metric.closedBall 0 (R : ℝ)) ∧
    ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ => z ^ n * c n) (f z)

theorem UnitContinuation.summable {c : ℕ → ℂ} (h : UnitContinuation c) :
    Summable c := by
  obtain ⟨f,R,hR,hd,hg⟩ := h
  have hp : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    simpa only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add] using hg
  obtain ⟨r,hr⟩ := hp
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hball := hr.exchange_radius (hd.hasFPowerSeriesOnBall hR0)
  have h1 : (1 : ℂ) ∈ Metric.eball (0 : ℂ) (R : ℝ≥0∞) := by
    have hlt : ‖(1 : ℂ)‖₊ < R := by simpa only [nnnorm_one] using hR
    exact mem_eball_zero_iff.mpr (ENNReal.coe_lt_coe.mpr hlt)
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]
    using (hball.hasSum h1).summable

theorem UnitContinuation.norm_bound {c : ℕ → ℂ} (h : UnitContinuation c) :
    ∃ D : ℝ, 0 < D ∧ ∀ m, ‖c m‖ ≤ D := by
  have hs : Summable (fun n => ‖c n‖) := h.summable.norm
  refine ⟨max 1 (∑' n, ‖c n‖), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro m
  exact (hs.le_tsum m (fun n _ => norm_nonneg (c n))).trans (le_max_right _ _)

end AttackOnTPC.RHTPC
