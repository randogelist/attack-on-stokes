import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The cutoff rate on the boundary path used for prime-power reconstruction. -/

noncomputable section

open Filter Topology

namespace AHVR.PrimeReconstruction

/-- The exponent loss permitted by partial summation at the moving abscissa. -/
def primeTailRate (k X : ℕ) : ℝ :=
  (Real.sqrt (Real.log (X : ℝ))) ^ k * Real.exp (-(Real.sqrt (Real.log (X : ℝ))))

theorem primeTailRate_nonneg (k X : ℕ) : 0 ≤ primeTailRate k X :=
  mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.exp_pos _).le

theorem sqrtLogCutoff_tendsto_atTop :
    Tendsto (fun X : ℕ => Real.sqrt (Real.log (X : ℝ))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem primeTailRate_tendsto_zero (k : ℕ) :
    Tendsto (primeTailRate k) atTop (𝓝 0) :=
  (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp sqrtLogCutoff_tendsto_atTop

theorem scaled_primeTailRate_tendsto_zero (C : ℝ) (k : ℕ) :
    Tendsto (fun X => C * primeTailRate k X) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_const_nhds (x := C)).mul (primeTailRate_tendsto_zero k)

end AHVR.PrimeReconstruction
