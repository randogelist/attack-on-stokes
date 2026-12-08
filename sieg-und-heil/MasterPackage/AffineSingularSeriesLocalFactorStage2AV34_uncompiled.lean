import MasterPackage.AffineRootCountLocalArithmeticV34_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.AffineSingularSeriesLocalFactorStage2AV34

open ChallengerDefinitions
open AffinePrimitiveLocalArithmeticV34
open AffineRootCountLocalArithmeticV34

attribute [local instance] Classical.propDecidable

/-!
# V34 Stage 2A: local singular-factor estimates — UNCOMPILED

This module begins only after the dependency-isolated finite root-count theorem.
It contains the local positivity and inverse-square defect estimates needed for
Euler-product convergence.  It imports neither V32 nor V33.
-/

/-- Admissibility leaves at least one residue un-killed at every prime. -/
theorem localRootCount_lt_prime
    (S : FiniteAffineSystem) (hAdm : S.Admissible)
    (p : ℕ) (hp : p.Prime) :
    S.localRootCount p < p := by
  classical
  obtain ⟨r, hr, hAvoid⟩ := hAdm p hp
  let roots := (Finset.range p).filter
    (fun a => ∃ L ∈ S.forms, L.eval a % p = 0)
  have hrange : r ∈ Finset.range p := Finset.mem_range.mpr hr
  have hsub : roots ⊆ (Finset.range p).erase r := by
    intro a ha
    have hm := Finset.mem_filter.mp ha
    apply Finset.mem_erase.mpr
    refine ⟨?_, hm.1⟩
    intro he
    subst a
    obtain ⟨L, hL, hzero⟩ := hm.2
    exact hAvoid L hL hzero
  unfold FiniteAffineSystem.localRootCount
  change roots.card < p
  calc
    _ ≤ ((Finset.range p).erase r).card := Finset.card_le_card hsub
    _ < p := by
      simpa using Finset.card_erase_lt_of_mem hrange

/-- Every local factor of an admissible affine system is strictly positive. -/
theorem singularFactor_pos
    (S : FiniteAffineSystem) (hAdm : S.Admissible) (p : ℕ) :
    0 < S.singularFactor p := by
  unfold FiniteAffineSystem.singularFactor
  by_cases hp : p.Prime
  · rw [if_pos hp]
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have hroot : (S.localRootCount p : ℝ) < p := by
      exact_mod_cast localRootCount_lt_prime S hAdm p hp
    have hnum : 0 < 1 - (S.localRootCount p : ℝ) / (p : ℝ) := by
      apply sub_pos.mpr
      exact (div_lt_iff₀ hp0).2 (by simpa using hroot)
    have hden : 0 < 1 - 1 / (p : ℝ) := by
      apply sub_pos.mpr
      exact (div_lt_iff₀ hp0).2 (by
        simpa only [one_mul] using
          (show (1 : ℝ) < (p : ℝ) by exact_mod_cast hp.one_lt))
    exact div_pos hnum (pow_pos hden _)
  · simp [hp]

/-- Bernoulli lower bound for the local denominator. -/
theorem one_sub_pow_ge_linear
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * t ≤ (1 - t) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    calc
      _ ≤ (1 - (k : ℝ) * t) * (1 - t) := by
        have h : 0 ≤ (k : ℝ) * t ^ 2 := by positivity
        nlinarith only [h]
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ht1)

/-- Quadratic upper bound for the same denominator. -/
theorem one_sub_pow_le_quadratic
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    (1 - t) ^ k ≤
      1 - (k : ℝ) * t + (k : ℝ) ^ 2 * t ^ 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    calc
      _ ≤ (1 - (k : ℝ) * t + (k : ℝ) ^ 2 * t ^ 2) * (1 - t) :=
        mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ht1)
      _ = 1 - ((k : ℝ) + 1) * t + ((k : ℝ) + 1) ^ 2 * t ^ 2 -
          ((k : ℝ) + 1) * t ^ 2 - (k : ℝ) ^ 2 * t ^ 3 := by ring
      _ ≤ _ := by
        have h1 : 0 ≤ ((k : ℝ) + 1) * t ^ 2 := by positivity
        have h2 : 0 ≤ (k : ℝ) ^ 2 * t ^ 3 := by positivity
        linarith

/-- Beyond the finite head, the local factor is at most one. -/
theorem singularFactor_le_one_of_large_prime
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficientV34 S ^ 2 < p) :
    S.singularFactor p ≤ 1 := by
  unfold FiniteAffineSystem.singularFactor
  rw [if_pos hp,
    localRootCount_eq_card_of_large_prime S hEligible p hp hLarge]
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have ht0 : 0 ≤ 1 / (p : ℝ) := by positivity
  have ht1 : 1 / (p : ℝ) < 1 :=
    (div_lt_iff₀ hp0).2 (by
      simpa only [one_mul] using
        (show (1 : ℝ) < (p : ℝ) by exact_mod_cast hp.one_lt))
  have hb : 0 < (1 - 1 / (p : ℝ)) ^ S.forms.card :=
    pow_pos (sub_pos.mpr ht1) _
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
  have hx2 : 2 ≤ x := by dsimp [x]; exact_mod_cast hp.two_le
  have hx0 : 0 < x := by linarith
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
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
  have hrNat : S.localRootCount p ≤ S.forms.card := by
    exact (localRootCount_eq_card_of_large_prime
      S hEligible p hp hLarge).le
  have hr : (S.localRootCount p : ℝ) ≤ (k : ℝ) := by
    dsimp [k]
    exact_mod_cast hrNat
  have hrT := mul_le_mul_of_nonneg_right hr ht0
  have hq := one_sub_pow_le_quadratic t ht0 ht1 k
  have hbad :
      b - (1 - (S.localRootCount p : ℝ) * t) ≤
        (k : ℝ) ^ 2 * t ^ 2 := by
    dsimp [b]
    linarith only [hq, hrT]
  have hfactor :
      S.singularFactor p =
        (1 - (S.localRootCount p : ℝ) * t) / b := by
    simp [FiniteAffineSystem.singularFactor, hp, x, t, b, k,
      div_eq_mul_inv]
  have hscale :
      (k : ℝ) ^ 2 * t ^ 2 / b ≤
        (k : ℝ) ^ 2 * t ^ 2 * (2 : ℝ) ^ k := by
    apply (div_le_iff₀ hb0).2
    have h := mul_le_mul_of_nonneg_left hbScaled
      (show 0 ≤ (k : ℝ) ^ 2 * t ^ 2 by positivity)
    simpa only [mul_one, mul_assoc] using h
  calc
    1 - S.singularFactor p =
        (b - (1 - (S.localRootCount p : ℝ) * t)) / b := by
      rw [hfactor]
      field_simp [hb0.ne'] <;> ring
    _ ≤ (k : ℝ) ^ 2 * t ^ 2 / b :=
      div_le_div_of_nonneg_right hbad hb0.le
    _ ≤ (k : ℝ) ^ 2 * t ^ 2 * (2 : ℝ) ^ k := hscale
    _ = _ := by
      dsimp [t, x, k]
      rw [div_pow, one_pow]
      ring

/-- Absolute local-factor deviation is inverse-square beyond a finite head. -/
theorem singularFactor_abs_defect_of_large
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hLarge : affineEnvelopeCoefficientV34 S ^ 2 < p) :
    |S.singularFactor p - 1| ≤
      ((S.forms.card : ℝ) ^ 2 * (2 : ℝ) ^ S.forms.card) /
        (p : ℝ) ^ 2 := by
  by_cases hp : p.Prime
  · have hle := singularFactor_le_one_of_large_prime
      S hEligible p hp hLarge
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact singularFactor_lower_defect_bound_of_large_prime
      S hEligible p hp hLarge
  · simp only [FiniteAffineSystem.singularFactor, if_neg hp,
      sub_self, abs_zero]
    positivity

#print axioms MasterPackage.AffineSingularSeriesLocalFactorStage2AV34.localRootCount_lt_prime
#print axioms MasterPackage.AffineSingularSeriesLocalFactorStage2AV34.singularFactor_pos
#print axioms MasterPackage.AffineSingularSeriesLocalFactorStage2AV34.one_sub_pow_ge_linear
#print axioms MasterPackage.AffineSingularSeriesLocalFactorStage2AV34.one_sub_pow_le_quadratic
#print axioms MasterPackage.AffineSingularSeriesLocalFactorStage2AV34.singularFactor_le_one_of_large_prime
#print axioms MasterPackage.AffineSingularSeriesLocalFactorStage2AV34.singularFactor_lower_defect_bound_of_large_prime
#print axioms MasterPackage.AffineSingularSeriesLocalFactorStage2AV34.singularFactor_abs_defect_of_large

end MasterPackage.AffineSingularSeriesLocalFactorStage2AV34
