import ZETA7_GDMRH_CONDITIONAL.Spine.PhaseLimit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
Prime-only corrections on the actual real absolute-convergence ray.
No continuation of the prime-power correction across Re s = 1 is needed.
All bounds below are independent of the moving prime modulus q.
-/
set_option autoImplicit false
noncomputable section
open scoped Topology BigOperators
open Filter

namespace Zeta7GDMRH

def progressionMangoldtWeight (L n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod L) n

def realFullTerm (L n : ℕ) (α σ : ℝ) : ℂ :=
  ((progressionMangoldtWeight L n / (n : ℝ) ^ σ : ℝ) : ℂ) * phaseAt 3 n α

def realMixedTerm (L q n : ℕ) (α σ : ℝ) : ℂ :=
  if (n : ZMod q) = 0 then 0 else realFullTerm L n α σ

def realPrimePowerTerm (L q n : ℕ) (α σ : ℝ) : ℂ :=
  if n.Prime ∨ (n : ZMod q) = 0 then 0 else realFullTerm L n α σ

def realMixedMangoldtSeries (L q : ℕ) (α σ : ℝ) : ℂ :=
  (L.totient : ℂ) * ∑' n : ℕ, realMixedTerm L q n α σ

def nonprimeEnvelope (L n : ℕ) : ℝ :=
  (if n.Prime then 0 else progressionMangoldtWeight L n) / (n : ℝ)

theorem nonprimeEnvelope_summable (L : ℕ) :
    Summable (nonprimeEnvelope L) := by
  exact ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div
    (a := (1 : ZMod L))

theorem nonprimeEnvelope_nonneg (L n : ℕ) : 0 ≤ nonprimeEnvelope L n := by
  unfold nonprimeEnvelope
  apply div_nonneg
  · split_ifs
    · exact le_rfl
    · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg _ _
  · positivity

private theorem residueWeight_nonneg (L n : ℕ) :
    0 ≤ progressionMangoldtWeight L n :=
  ArithmeticFunction.vonMangoldt.residueClass_nonneg _ _

private theorem residueWeight_rpow_le (L n : ℕ) (σ : ℝ) (hσ : 1 ≤ σ) :
    progressionMangoldtWeight L n / (n : ℝ) ^ σ ≤
      progressionMangoldtWeight L n / (n : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp [progressionMangoldtWeight]
  · have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn1 : 1 ≤ (n : ℝ) := by
      exact_mod_cast (show 1 ≤ n by omega)
    have hpow : (n : ℝ) ≤ (n : ℝ) ^ σ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hσ
    exact div_le_div_of_nonneg_left (residueWeight_nonneg L n) hnpos hpow

theorem realFullTerm_norm (L n : ℕ) (α σ : ℝ) :
    ‖realFullTerm L n α σ‖ = progressionMangoldtWeight L n / (n : ℝ) ^ σ := by
  rw [realFullTerm, norm_mul, phaseAt_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg]
  exact div_nonneg (residueWeight_nonneg L n) (Real.rpow_nonneg (Nat.cast_nonneg n) σ)

theorem realPrimePowerTerm_norm_le (L q n : ℕ) (α σ : ℝ) (hσ : 1 ≤ σ) :
    ‖realPrimePowerTerm L q n α σ‖ ≤ nonprimeEnvelope L n := by
  by_cases h : n.Prime ∨ (n : ZMod q) = 0
  · rw [realPrimePowerTerm, if_pos h, norm_zero]
    exact nonprimeEnvelope_nonneg L n
  · have hp : ¬ n.Prime := fun hp => h (Or.inl hp)
    rw [realPrimePowerTerm, if_neg h, realFullTerm_norm, nonprimeEnvelope, if_neg hp]
    exact residueWeight_rpow_le L n σ hσ

theorem realPrimePowerTerm_summable (L q : ℕ) (α σ : ℝ) (hσ : 1 ≤ σ) :
    Summable (fun n : ℕ => realPrimePowerTerm L q n α σ) :=
  (nonprimeEnvelope_summable L).of_norm_bounded
    (fun n => realPrimePowerTerm_norm_le L q n α σ hσ)

theorem realPrimePowerSeries_norm_le (L q : ℕ) (α σ : ℝ) (hσ : 1 ≤ σ) :
    ‖∑' n : ℕ, realPrimePowerTerm L q n α σ‖ ≤ ∑' n, nonprimeEnvelope L n :=
  tsum_of_norm_bounded (nonprimeEnvelope_summable L).hasSum
    (fun n => realPrimePowerTerm_norm_le L q n α σ hσ)

theorem realExceptionalPrime_norm_le_one (L q : ℕ) (hp : q.Prime)
    (α σ : ℝ) (hσ : 1 ≤ σ) : ‖realFullTerm L q α σ‖ ≤ 1 := by
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hp.pos
  rw [realFullTerm_norm]
  calc
    _ ≤ progressionMangoldtWeight L q / (q : ℝ) :=
      residueWeight_rpow_le L q σ hσ
    _ ≤ ArithmeticFunction.vonMangoldt q / (q : ℝ) :=
      div_le_div_of_nonneg_right (ArithmeticFunction.vonMangoldt.residueClass_le _ _) hqpos.le
    _ ≤ Real.log (q : ℝ) / (q : ℝ) :=
      div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log hqpos.le
    _ ≤ 1 := (div_le_iff₀ hqpos).mpr (by
      simpa only [one_mul] using Real.log_le_self hqpos.le)

theorem realMixedTerm_split (L q n : ℕ) (hp : q.Prime) (α σ : ℝ) :
    realMixedTerm L q n α σ =
      (primeTerm L n σ : ℂ) * phaseAt 3 n α + realPrimePowerTerm L q n α σ -
        (if n = q then realFullTerm L q α σ else 0) := by
  by_cases hn : n.Prime
  · have heq : (n : ZMod q) = 0 ↔ n = q :=
      (ZMod.natCast_eq_zero_iff n q).trans (hn.dvd_iff_eq hp.ne_one)
    by_cases h : n = q
    · have hz := heq.mpr h
      subst n
      simp [realMixedTerm, realPrimePowerTerm, realFullTerm,
        progressionMangoldtWeight, primeTerm, progressionPrimeWeight, hp, hz]
    · have hz : (n : ZMod q) ≠ 0 := fun hz => h (heq.mp hz)
      simp [realMixedTerm, realPrimePowerTerm, realFullTerm,
        progressionMangoldtWeight, primeTerm, progressionPrimeWeight, hn, h, hz]
  · have hne : n ≠ q := by
      intro h
      subst n
      exact hn hp
    have hprime0 : primeTerm L n σ = 0 := by
      simp [primeTerm, progressionPrimeWeight, hn]
    rw [hprime0, Complex.ofReal_zero, zero_mul, zero_add, if_neg hne, sub_zero]
    simp [realMixedTerm, realPrimePowerTerm, hn]

theorem realMixedMangoldtSeries_split (L q : ℕ) (hL : 2 ≤ L) (hp : q.Prime)
    (α σ : ℝ) (hσ : 1 < σ) :
    realMixedMangoldtSeries L q α σ =
      rationalPhasePrimeSeries 3 L α σ +
        (L.totient : ℂ) * (∑' n : ℕ, realPrimePowerTerm L q n α σ) -
        (L.totient : ℂ) * realFullTerm L q α σ := by
  have hprime : Summable (fun n : ℕ => (primeTerm L n σ : ℂ) * phaseAt 3 n α) :=
    (primeSeries_summable L hL σ hσ).of_norm_bounded (fun n => by
      rw [norm_mul, phaseAt_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (primeTerm_nonneg_local L n σ)])
  have hpower := realPrimePowerTerm_summable L q α σ hσ.le
  have hsum : HasSum (fun n : ℕ => realMixedTerm L q n α σ)
      ((∑' n : ℕ, (primeTerm L n σ : ℂ) * phaseAt 3 n α) +
        (∑' n : ℕ, realPrimePowerTerm L q n α σ) - realFullTerm L q α σ) := by
    apply ((hprime.hasSum.add hpower.hasSum).sub
      (hasSum_ite_eq q (realFullTerm L q α σ))).congr_fun
    intro n
    exact (realMixedTerm_split L q n hp α σ).symm
  rw [realMixedMangoldtSeries, hsum.tsum_eq, rationalPhasePrimeSeries]
  ring

def realPrimeCorrectionBound (L : ℕ) : ℝ :=
  (L.totient : ℝ) * ((∑' n : ℕ, nonprimeEnvelope L n) + 1)

theorem realPrimeCorrectionBound_nonneg (L : ℕ) : 0 ≤ realPrimeCorrectionBound L := by
  unfold realPrimeCorrectionBound
  exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (tsum_nonneg
    (nonprimeEnvelope_nonneg L)) zero_le_one)

/-- Exact prime-power removal plus the exceptional prime q, uniformly
bounded on the whole real ray sigma > 1, independent of q and alpha. -/
theorem realPrime_mixed_difference_bound (L q : ℕ) (hL : 2 ≤ L) (hp : q.Prime)
    (α σ : ℝ) (hσ : 1 < σ) :
    ‖rationalPhasePrimeSeries 3 L α σ - realMixedMangoldtSeries L q α σ‖ ≤
      realPrimeCorrectionBound L := by
  let P := ∑' n : ℕ, realPrimePowerTerm L q n α σ
  let E := realFullTerm L q α σ
  have he : rationalPhasePrimeSeries 3 L α σ - realMixedMangoldtSeries L q α σ =
      (L.totient : ℂ) * (E - P) := by
    rw [realMixedMangoldtSeries_split L q hL hp α σ hσ]
    dsimp [E, P]
    ring
  have hP : ‖P‖ ≤ ∑' n, nonprimeEnvelope L n :=
    realPrimePowerSeries_norm_le L q α σ hσ.le
  have hE : ‖E‖ ≤ 1 := realExceptionalPrime_norm_le_one L q hp α σ hσ.le
  rw [he, norm_mul, Complex.norm_natCast, realPrimeCorrectionBound]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (norm_sub_le E P).trans (by linarith)

end Zeta7GDMRH
