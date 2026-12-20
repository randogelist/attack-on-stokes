import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Basic

/-!
# Uniqueness of coefficient sequences for complex disk evaluations

An actual power series sum on a neighborhood of zero determines all
coefficients. No square-summability or boundary assumption is needed.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

open Filter
open scoped Topology

private theorem series_germ_of_hasSum {c : ℕ → ℂ} {f : ℂ → ℂ}
    (hc : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => c n * z ^ n) (f z)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) (0 : ℂ) := by
  apply hasFPowerSeriesAt_iff'.mpr
  filter_upwards [hc] with z hz
  simp only [sub_zero, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
  exact hz.congr_fun (fun n => mul_comm (z ^ n) (c n))

theorem coeff_unique_germ {c d : ℕ → ℂ} {f : ℂ → ℂ}
    (hc : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => c n * z ^ n) (f z))
    (hd : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => d n * z ^ n) (f z)) :
    c = d :=
  FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((series_germ_of_hasSum hc).eq_formalMultilinearSeries (series_germ_of_hasSum hd))

theorem coeff_unique {c d : ℕ → ℂ} {f : ℂ → ℂ}
    (hc : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => c n * z ^ n) (f z))
    (hd : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => d n * z ^ n) (f z)) :
    c = d := by
  have hball : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  exact coeff_unique_germ (f := f) (hball.mono hc) (hball.mono hd)

end PrimeRadialHeatIsometry.PrincipalBridge

end
