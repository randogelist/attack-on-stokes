import MasterPackage.AffineLargePrimeFactorFormulaV34_uncompiled
import MasterPackage.AffineBernoulliBoundsV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineSingularSeriesLocalFactorStage2AV34

open ChallengerDefinitions
open AffinePrimitiveLocalArithmeticV34
open AffineLargePrimeFactorFormulaV34

/-!
# V34 large-prime affine factor bounds — UNCOMPILED

This micro-rib starts from the exact large-prime factor formula and the isolated
Bernoulli inequalities.  It proves the one-sided factor bound and the
inverse-square lower-defect estimate, but does not yet form an absolute value,
summability statement, or Euler product.

It imports neither V32 nor V33.  No native work-pass, certification,
database-admission, or binary-publication claim is attached.
-/

/-- Beyond the finite head, the local factor is at most one. -/
theorem singularFactor_le_one_of_large_prime
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficientV34 S ^ 2 < p) :
    S.singularFactor p ≤ 1 := by
  rw [singularFactor_eq_card_formula_of_large_prime
    S hEligible p hp hLarge]
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have ht0 : 0 ≤ 1 / (p : ℝ) := by positivity
  have ht1 : 1 / (p : ℝ) < 1 :=
    (div_lt_iff₀ hp0).2 (by
      simpa only [one_mul] using
        (show (1 : ℝ) < (p : ℝ) by exact_mod_cast hp.one_lt))
  have hb : 0 < (1 - 1 / (p : ℝ)) ^ S.forms.card :=
    largePrimeFactorDenominator_pos S p hp
  apply (div_le_iff₀ hb).2
  simpa [div_eq_mul_inv, mul_assoc] using
    one_sub_pow_ge_linear
      (1 / (p : ℝ)) ht0 ht1.le S.forms.card

/-- A large-prime factor can fall below one only by an inverse-square amount. -/
theorem singularFactor_lower_defect_bound_of_large_prime
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficientV34 S ^ 2 < p) :
    1 - S.singularFactor p ≤
      ((S.forms.card : ℝ) ^ 2 * (2 : ℝ) ^ S.forms.card) /
        (p : ℝ) ^ 2 := by
  let k := S.forms.card
  let x : ℝ := p
  let t : ℝ := 1 / x
  let b : ℝ := (1 - t) ^ k
  have hx2 : 2 ≤ x := by
    dsimp [x]
    exact_mod_cast hp.two_le
  have hx0 : 0 < x := by linarith
  have ht0 : 0 ≤ t := by
    dsimp [t]
    positivity
  have htHalf : t ≤ 1 / 2 := by
    dsimp [t]
    apply (div_le_iff₀ hx0).2
    linarith
  have ht1 : t ≤ 1 := by linarith
  have hb0 : 0 < b := by
    dsimp [b]
    exact pow_pos (by linarith) _
  have hbLow : (1 / 2 : ℝ) ^ k ≤ b := by
    dsimp [b]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hbScaled : 1 ≤ (2 : ℝ) ^ k * b := by
    calc
      1 = (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
        rw [← mul_pow]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hbLow (by positivity)
  have hq := one_sub_pow_le_quadratic t ht0 ht1 k
  have hbad :
      b - (1 - (k : ℝ) * t) ≤
        (k : ℝ) ^ 2 * t ^ 2 := by
    dsimp [b]
    linarith only [hq]
  have hfactorRaw :=
    singularFactor_eq_card_formula_of_large_prime
      S hEligible p hp hLarge
  have hfactor :
      S.singularFactor p = (1 - (k : ℝ) * t) / b := by
    simpa [k, x, t, b, div_eq_mul_inv, mul_assoc] using hfactorRaw
  have hscale :
      (k : ℝ) ^ 2 * t ^ 2 / b ≤
        (k : ℝ) ^ 2 * t ^ 2 * (2 : ℝ) ^ k := by
    apply (div_le_iff₀ hb0).2
    have h := mul_le_mul_of_nonneg_left hbScaled
      (show 0 ≤ (k : ℝ) ^ 2 * t ^ 2 by positivity)
    simpa only [mul_one, mul_assoc] using h
  calc
    1 - S.singularFactor p =
        (b - (1 - (k : ℝ) * t)) / b := by
      rw [hfactor]
      field_simp [hb0.ne'] <;> ring
    _ ≤ (k : ℝ) ^ 2 * t ^ 2 / b :=
      div_le_div_of_nonneg_right hbad hb0.le
    _ ≤ (k : ℝ) ^ 2 * t ^ 2 * (2 : ℝ) ^ k := hscale
    _ = _ := by
      dsimp [t, x, k]
      rw [div_pow, one_pow]
      ring

#print axioms MasterPackage.AffineSingularSeriesLocalFactorStage2AV34.singularFactor_le_one_of_large_prime
#print axioms MasterPackage.AffineSingularSeriesLocalFactorStage2AV34.singularFactor_lower_defect_bound_of_large_prime

end MasterPackage.AffineSingularSeriesLocalFactorStage2AV34
