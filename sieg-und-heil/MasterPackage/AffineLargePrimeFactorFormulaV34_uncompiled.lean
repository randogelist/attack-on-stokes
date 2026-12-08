import MasterPackage.AffineRootCountLocalArithmeticV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineLargePrimeFactorFormulaV34

open ChallengerDefinitions
open AffinePrimitiveLocalArithmeticV34
open AffineRootCountLocalArithmeticV34

/-!
# V34 exact large-prime local-factor formula — UNCOMPILED

Once the local root count equals the number of affine forms, the corresponding
Euler factor has a literal closed form. This module isolates that rewrite before
any Bernoulli estimate, inverse-square bound, summability argument, or
prime-power input is introduced.

It imports neither V32 nor V33 and remains source-only pending an exact native
audit.
-/

/-- Beyond the coefficient envelope, the local factor is the cardinality model factor. -/
theorem singularFactor_eq_card_formula_of_large_prime
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficientV34 S ^ 2 < p) :
    S.singularFactor p =
      (1 - (S.forms.card : ℝ) / (p : ℝ)) /
        (1 - 1 / (p : ℝ)) ^ S.forms.card := by
  unfold FiniteAffineSystem.singularFactor
  rw [if_pos hp,
    localRootCount_eq_card_of_large_prime S hEligible p hp hLarge]

/-- The denominator in the exact large-prime formula is strictly positive. -/
theorem largePrimeFactorDenominator_pos
    (S : FiniteAffineSystem)
    (p : ℕ) (hp : p.Prime) :
    0 < (1 - 1 / (p : ℝ)) ^ S.forms.card := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hbase : 0 < 1 - 1 / (p : ℝ) := by
    apply sub_pos.mpr
    exact (div_lt_one hp0).2 (by exact_mod_cast hp.one_lt)
  exact pow_pos hbase _

/-- Admissibility makes the numerator in the prime local-factor formula positive. -/
theorem primeFactorNumerator_pos
    (S : FiniteAffineSystem) (hAdm : S.Admissible)
    (p : ℕ) (hp : p.Prime) :
    0 < 1 - (S.localRootCount p : ℝ) / (p : ℝ) := by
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
  have hrootNat : S.localRootCount p < p := by
    unfold FiniteAffineSystem.localRootCount
    change roots.card < p
    calc
      _ ≤ ((Finset.range p).erase r).card := Finset.card_le_card hsub
      _ < p := by
        simpa using Finset.card_erase_lt_of_mem hrange
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  apply sub_pos.mpr
  apply (div_lt_one hp0).2
  exact_mod_cast hrootNat

#print axioms MasterPackage.AffineLargePrimeFactorFormulaV34.singularFactor_eq_card_formula_of_large_prime
#print axioms MasterPackage.AffineLargePrimeFactorFormulaV34.largePrimeFactorDenominator_pos
#print axioms MasterPackage.AffineLargePrimeFactorFormulaV34.primeFactorNumerator_pos

end MasterPackage.AffineLargePrimeFactorFormulaV34
