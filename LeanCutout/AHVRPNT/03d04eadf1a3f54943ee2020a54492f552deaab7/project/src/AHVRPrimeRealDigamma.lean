import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The Gamma recurrence computes the unit secant of log Gamma. On the
positive real axis convexity bounds the digamma function by this secant. -/

noncomputable section

namespace AHVR.PrimeReconstruction

theorem digamma_re_ofReal_le_log {u : ℝ} (hu : 0 < u) :
    (Complex.digamma (u : ℂ)).re ≤ Real.log u := by
  have hΓ : 0 < Real.Gamma u := Real.Gamma_pos_of_pos hu
  have hcomplex : DifferentiableAt ℂ Complex.Gamma (u : ℂ) := by
    apply Complex.differentiableAt_Gamma
    intro m hm
    have hr := congrArg Complex.re hm
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hr
    linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have hreal : HasDerivAt Real.Gamma (deriv Complex.Gamma (u : ℂ)).re u :=
    hcomplex.hasDerivAt.real_of_complex
  have hd : HasDerivAt (Real.log ∘ Real.Gamma)
      ((deriv Complex.Gamma (u : ℂ)).re / Real.Gamma u) u := hreal.log hΓ.ne'
  have hsec : slope (Real.log ∘ Real.Gamma) u (u + 1) = Real.log u := by
    rw [slope_def_field]
    change (Real.log (Real.Gamma (u + 1)) - Real.log (Real.Gamma u)) /
      (u + 1 - u) = Real.log u
    rw [Real.Gamma_add_one hu.ne', Real.log_mul hu.ne' hΓ.ne',
      show u + 1 - u = 1 by ring, div_one, add_sub_cancel_right]
  have hbound := Real.convexOn_log_Gamma.le_slope_of_hasDerivAt
    (show u ∈ Set.Ioi (0 : ℝ) from hu)
    (show u + 1 ∈ Set.Ioi (0 : ℝ) from add_pos hu zero_lt_one) (lt_add_one u) hd
  rw [Complex.digamma_def, logDeriv_apply, Complex.Gamma_ofReal, Complex.div_ofReal_re]
  rw [hsec] at hbound
  exact hbound

end AHVR.PrimeReconstruction
