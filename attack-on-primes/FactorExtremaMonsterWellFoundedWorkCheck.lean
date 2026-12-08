import FactorExtremaMonsterWellFounded

/-!
# Work check for strict well-founded Monster descent

This target isolates residual alignment, positivity, strict decrease, exact
rank decrease, and the two-direction well-founded witness.

Native success is a scoped work pass, not final certification or A-Tier
promotion.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster
namespace WellFoundedWorkCheck

example (factors : List ℕ) :
    (peelSteps factors).map (fun step => step.current) ++ [1] =
      suffixProducts factors :=
  peelSteps_currents_append_one factors

example {n : ℕ} (hn : 1 < n) :
    (leastWellFoundedPeelPath hn).path.residuals =
      (leastWellFoundedPeelPath hn).path.steps.map
        (fun step => step.current) ++ [1] :=
  (leastWellFoundedPeelPath hn).residual_alignment

example {n : ℕ} (hn : 1 < n) {step : MultiplicativePeelStep}
    (hstep : step ∈ (leastWellFoundedPeelPath hn).path.steps) :
    0 < step.next ∧
      step.next < step.current ∧
      Ω step.next = Ω step.current - 1 := by
  exact ⟨(leastWellFoundedPeelPath hn).next_positive step hstep,
    (leastWellFoundedPeelPath hn).strict_descent step hstep,
    (leastWellFoundedPeelPath hn).rank_descent step hstep⟩

example {n : ℕ} (hn : 1 < n) {step : MultiplicativePeelStep}
    (hstep : step ∈ (greatestWellFoundedPeelPath hn).path.steps) :
    0 < step.next ∧
      step.next < step.current ∧
      Ω step.next = Ω step.current - 1 := by
  exact ⟨(greatestWellFoundedPeelPath hn).next_positive step hstep,
    (greatestWellFoundedPeelPath hn).strict_descent step hstep,
    (greatestWellFoundedPeelPath hn).rank_descent step hstep⟩

example {n : ℕ} (hn : 1 < n) :
    Nonempty (WellFoundedMultiplicativeBVDescentWitness n) :=
  ⟨wellFoundedMultiplicativeBVDescentWitness hn⟩

end WellFoundedWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.primeList_prod_pos
#check @FactorExtrema.Monster.peelSteps_currents_append_one
#check @FactorExtrema.Monster.peelStep_next_pos_of_prime_factors
#check @FactorExtrema.Monster.peelStep_next_lt_current_of_prime_factors
#check @FactorExtrema.Monster.peelStep_rank_drop_of_prime_factors
#check @FactorExtrema.Monster.WellFoundedPeelPath
#check @FactorExtrema.Monster.wellFoundedPeelPath
#check @FactorExtrema.Monster.leastWellFoundedPeelPath
#check @FactorExtrema.Monster.greatestWellFoundedPeelPath
#check @FactorExtrema.Monster.WellFoundedMultiplicativeBVDescentWitness
#check @FactorExtrema.Monster.wellFoundedMultiplicativeBVDescentWitness

#print axioms FactorExtrema.Monster.primeList_prod_pos
#print axioms FactorExtrema.Monster.peelSteps_currents_append_one
#print axioms FactorExtrema.Monster.peelStep_next_pos_of_prime_factors
#print axioms FactorExtrema.Monster.peelStep_next_lt_current_of_prime_factors
#print axioms FactorExtrema.Monster.peelStep_rank_drop_of_prime_factors
#print axioms FactorExtrema.Monster.wellFoundedPeelPath
#print axioms FactorExtrema.Monster.leastWellFoundedPeelPath
#print axioms FactorExtrema.Monster.greatestWellFoundedPeelPath
#print axioms FactorExtrema.Monster.wellFoundedMultiplicativeBVDescentWitness
