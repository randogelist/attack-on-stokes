import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# Analyticity and derivatives from a scalar power series

Convergence at one nonzero interior point supplies a positive lower bound
on the formal radius. Evaluation on the diagonal then recovers each
ordinary derivative from its scalar coefficient.
-/

open Filter FormalMultilinearSeries
open scoped Topology ENNReal NNReal

namespace OZDI.FixedPair

theorem series_analytic (g : ℕ → ℂ) (F : ℂ → ℂ)
    (h : ∀ z : ℂ, ‖z‖ < 1 / 2 → HasSum (fun n : ℕ => g n * z ^ n) (F z)) :
    AnalyticAt ℂ F 0 ∧
      ∀ n : ℕ, iteratedDeriv n F 0 = (n.factorial : ℂ) * g n := by
  let w : ℂ := 1 / 4
  have hw : ‖w‖ < 1 / 2 := by
    dsimp only [w]
    rw [norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  have hp : HasFPowerSeriesOnBall F (ofScalars ℂ g) 0 (‖w‖₊ : ℝ≥0∞) := by
    refine ⟨?_, ?_, ?_⟩
    · apply FormalMultilinearSeries.le_radius_of_tendsto (l := 0)
      simpa only [ofScalars_norm, coe_nnnorm, norm_mul, norm_pow, norm_zero] using
        (h w hw).summable.tendsto_atTop_zero.norm
    · exact ENNReal.coe_pos.mpr (nnnorm_pos.mpr (by norm_num [w]))
    · intro z hz
      have hzw : ‖z‖₊ < ‖w‖₊ := ENNReal.coe_lt_coe.mp (mem_eball_zero_iff.mp hz)
      have hzr : ‖z‖ < ‖w‖ := hzw
      simpa only [ofScalars_apply_eq, smul_eq_mul, zero_add] using h z (hzr.trans hw)
  refine ⟨hp.analyticAt, fun n => ?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hp.factorial_smul 1 n,
    ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul]

end OZDI.FixedPair
