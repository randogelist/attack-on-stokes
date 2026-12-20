import Mathlib
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.TruncatedPerronPsi

namespace RHRedWeakPNT

/-- In the half-plane of absolute convergence, the zeta series bounds
every character, uniformly in its modulus. -/
private theorem character_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 1 + 1 / (s.re - 1) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  refine le_trans ?_ (GlobalTheory.PerronPsi.zeta_bound hs)
  have hχ : HasSum (LSeries.term (fun n : ℕ => χ (n : ZMod q)) s)
      (LSeries (fun n : ℕ => χ (n : ZMod q)) s) :=
    (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).LSeriesHasSum
  have hζ : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) :=
    Real.summable_one_div_nat_rpow.2 hs
  refine hχ.norm_le_of_bounded hζ.hasSum ?_
  intro n
  rw [LSeries.norm_term_eq]
  split
  · positivity
  · exact div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)

/-- The principal character at distance R⁻¹⁶ to the right of one. -/
theorem principal (q : ℕ) [NeZero q] (R : ℝ) (hR : 4 ≤ R) :
    ‖DirichletCharacter.LFunctionTrivChar q (1 + (((R ^ 16)⁻¹ : ℝ) : ℂ))‖ ≤ R ^ 17 := by
  let s : ℂ := 1 + (((R ^ 16)⁻¹ : ℝ) : ℂ)
  have hR0 : 0 < R := by linarith
  have hre : s.re = 1 + (R ^ 16)⁻¹ := by
    simp only [s, Complex.add_re, Complex.one_re, Complex.ofReal_re]
  have hs : 1 < s.re := by
    rw [hre]
    exact lt_add_of_pos_right _ (inv_pos.mpr (pow_pos hR0 _))
  refine (character_bound (1 : DirichletCharacter ℂ q) hs).trans ?_
  rw [hre, add_sub_cancel_left, one_div, inv_inv]
  have hpow : 1 ≤ R ^ 16 := one_le_pow₀ (by linarith : 1 ≤ R)
  calc
    1 + R ^ 16 ≤ 2 * R ^ 16 := by linarith
    _ ≤ R * R ^ 16 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hR0.le _)
    _ = R ^ 17 := (pow_succ' R 16).symm

end RHRedWeakPNT
