import AHVRPNTChecks.PrimeHeatPrincipalBridge.Spine.Euler
import Mathlib.NumberTheory.LSeries.Dirichlet

set_option autoImplicit false
noncomputable section

namespace URHConditional.ZetaWord

open OverflowResidueRH

def node (i : ℕ) : ℝ := 6 + (i : ℝ)

theorem one_lt_node (i : ℕ) : 1 < node i := by
  unfold node
  linarith [Nat.cast_nonneg (α := ℝ) i]

/-- At level one, the shift of digamma absorbs the 1/s term in the completion. -/
private theorem principal_euler {s : ℂ} (hs : 1 < s.re) :
    logDerivativeResponse entireRiemannXi s =
      1 / (s - 1) + deriv riemannZeta s / riemannZeta s +
        Complex.digamma (s / 2 + 1) / 2 - (Real.log Real.pi : ℂ) / 2 := by
  classical
  have he : (1 : DirichletCharacter ℂ 1).Even := by
    change (1 : DirichletCharacter ℂ 1) (-1) = 1
    rw [Subsingleton.elim (-1 : ZMod 1) 1, map_one]
  have eqXi : AHVR.Character.completion (1 : DirichletCharacter ℂ 1) =
      entireRiemannXi := by
    funext z
    simp [AHVR.Character.completion]
  have hh : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m hm
    have hpos : 0 < (s / 2).re := by
      rw [Complex.div_ofNat_re]
      linarith
    rw [hm, Complex.neg_re, Complex.natCast_re] at hpos
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlog : Real.log (1 / Real.pi) = -Real.log Real.pi := by
    rw [Real.log_div one_ne_zero Real.pi_ne_zero, Real.log_one, zero_sub]
  have h := AHVR.PrimeReconstruction.HeatLink.response_in_euler_domain
    (1 : DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one hs
  unfold AHVR.characterResponse at h
  rw [eqXi, DirichletCharacter.LFunction_modOne_eq] at h
  simp only [AHVR.PrimeReconstruction.completionCorrection, if_pos rfl, if_pos he,
    Nat.cast_one, add_zero, hlog, Complex.ofReal_neg] at h
  change deriv entireRiemannXi s / entireRiemannXi s = _
  rw [h, Complex.digamma_apply_add_one _ hh, inv_div, div_eq_mul_inv (2 : ℂ) s]
  ring

/-- This is an ordinary absolutely convergent Dirichlet series, including its zero term. -/
theorem hasSum_node (i : ℕ) :
    HasSum (fun r : ℕ => ArithmeticFunction.vonMangoldt r / (r : ℝ) ^ (6 + i))
      (-(deriv riemannZeta (node i : ℂ) / riemannZeta (node i : ℂ))).re := by
  have hs : 1 < (node i : ℂ).re := one_lt_node i
  have hn : (node i : ℂ) ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hs
    norm_num at hs
  have hc : (node i : ℂ) = ((6 + i : ℕ) : ℂ) := by
    norm_num [node]
  have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).LSeriesHasSum
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div] at h
  unfold LSeriesHasSum at h
  apply (Complex.hasSum_re h).congr_fun
  intro r
  have heq : ((ArithmeticFunction.vonMangoldt r / (r : ℝ) ^ (6 + i) : ℝ) : ℂ) =
      (ArithmeticFunction.vonMangoldt r : ℂ) / (r : ℂ) ^ (6 + i) := by
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [LSeries.term_of_ne_zero' hn, hc, Complex.cpow_natCast]
  simpa only [Complex.ofReal_re] using congrArg Complex.re heq

theorem sum_node (i : ℕ) :
    Summable (fun r : ℕ => ArithmeticFunction.vonMangoldt r / (r : ℝ) ^ (6 + i)) :=
  (hasSum_node i).summable

theorem euler_node (i : ℕ) :
    (logDerivativeResponse entireRiemannXi (node i : ℂ)).re =
      1 / (node i - 1) -
        (∑' r : ℕ, ArithmeticFunction.vonMangoldt r / (r : ℝ) ^ (6 + i)) +
        (Complex.digamma ((node i : ℂ) / 2 + 1)).re / 2 - Real.log Real.pi / 2 := by
  have hs : 1 < (node i : ℂ).re := one_lt_node i
  have hpole : 1 / ((node i : ℂ) - 1) = ((1 / (node i - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  rw [principal_euler hs, hpole, (hasSum_node i).tsum_eq]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re,
    Complex.neg_re]
  ring

end URHConditional.ZetaWord
end
