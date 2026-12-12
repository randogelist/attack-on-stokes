import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.Core
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.NormCast

/-! Independent arithmetic carrier for the contracted route.
The older Inputs, PhaseCollapse and LogDerivative modules are not imported. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology AttackOnZetaSeriousCandidateKGRH
open scoped Topology

namespace Zeta7GDMRH

def kingsPolynomial (k n : ℕ) : ℕ := n ^ (3 * k - 1) * (n - 1)

def progressionPrimeWeight (L n : ℕ) : ℝ :=
  if n.Prime then ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod L) n else 0

theorem progressionPrimeWeight_eq_conjunction (L n : ℕ) :
    progressionPrimeWeight L n =
      if n.Prime ∧ (n : ZMod L) = 1 then ArithmeticFunction.vonMangoldt n else 0 := by
  by_cases hp : n.Prime <;> by_cases hc : (n : ZMod L) = 1 <;>
    simp [progressionPrimeWeight, ArithmeticFunction.vonMangoldt.residueClass,
      Set.indicator, hp, hc]

theorem progressionPrimeWeight_nonneg (L n : ℕ) : 0 ≤ progressionPrimeWeight L n := by
  by_cases hp : n.Prime
  · rw [progressionPrimeWeight, if_pos hp]
    exact ArithmeticFunction.vonMangoldt.residueClass_nonneg _ _
  · simp [progressionPrimeWeight, hp]

theorem progressionPrimeWeight_le (L n : ℕ) :
    progressionPrimeWeight L n ≤ ArithmeticFunction.vonMangoldt n := by
  by_cases hp : n.Prime
  · rw [progressionPrimeWeight, if_pos hp]
    exact ArithmeticFunction.vonMangoldt.residueClass_le _ _
  · simpa [progressionPrimeWeight, hp] using
      (ArithmeticFunction.vonMangoldt_nonneg (n := n))

def primeTerm (L n : ℕ) (σ : ℝ) : ℝ := progressionPrimeWeight L n / (n : ℝ) ^ σ

def primeSeries (L : ℕ) (σ : ℝ) : ℝ := ∑' n : ℕ, primeTerm L n σ

theorem primeTerm_nonneg_local (L n : ℕ) (σ : ℝ) : 0 ≤ primeTerm L n σ :=
  div_nonneg (progressionPrimeWeight_nonneg L n) (Real.rpow_nonneg (Nat.cast_nonneg n) σ)

-- Direct absolute comparison: no indicator-to-LSeries conversion.
theorem primeSeries_summable (L : ℕ) (hL : 2 ≤ L) (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun n : ℕ => primeTerm L n σ) := by
  have hbase : LSeriesSummable
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ))
      (show 1 < (σ : ℂ).re by simpa using hσ)
  change Summable (LSeries.term
    (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)) at hbase
  have hnbase : Summable (fun n : ℕ =>
      ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n‖) :=
    hbase.norm
  refine hnbase.of_nonneg_of_le (fun n => primeTerm_nonneg_local L n σ) ?_
  intro n
  by_cases hn : n = 0
  · subst n
    simp [primeTerm, progressionPrimeWeight]
  · rw [LSeries.norm_term_eq, if_neg hn, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.ofReal_re]
    exact div_le_div_of_nonneg_right (progressionPrimeWeight_le L n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) σ)

theorem progressionPrimeWeights_notSummable (L : ℕ) (hL : 2 ≤ L) :
    ¬ Summable (fun n : ℕ => progressionPrimeWeight L n / (n : ℝ)) := by
  letI : NeZero L := ⟨by omega⟩
  exact ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div
    (a := (1 : ZMod L)) isUnit_one

theorem progressionPrimePartialSums_tendsto_atTop (L : ℕ) (hL : 2 ≤ L) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      progressionPrimeWeight L n / (n : ℝ)) atTop atTop := by
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => div_nonneg (progressionPrimeWeight_nonneg L n) (Nat.cast_nonneg n))).mp
    (progressionPrimeWeights_notSummable L hL)

end Zeta7GDMRH
