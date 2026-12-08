import FactorExtremaMonsterConcrete

/-!
# Receiver-free work check for the concrete factor-extrema Monster theorem

This target forces elaboration of the explicit suffix-product descent model,
both complete divisor-valued peeling paths, exact multiplicative transitions,
terminal residuals, positivity, strict descent, exact `Ω` descent, the spectral
bridge, the collapse coordinate map, all five unconditional gate proofs, the
direct theorem route, the named certificate, and the public theorem package.

It imports no generic Monster specification or gate typeclass. Receiver
compatibility is checked in a separate target.

Native success remains a work pass, not final certification or A-Tier
promotion.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster
namespace ConcreteWorkCheck

example {n : ℕ} (hn : 1 < n) :
    n.minFac = maxPrimeFactor n ↔ IsPrimePow n := by
  have h := (MONSTER_THEOREM_CERTIFICATE hn).explicitCollapse hn
  exact h.1

example {n : ℕ} (hn : 1 < n) (hcomp : ¬n.Prime) :
    n.minFac * maxPrimeFactor n = n ↔ Ω n = 2 := by
  have h := (MONSTER_THEOREM_CERTIFICATE hn).explicitCollapse hn
  exact h.2.2 hcomp

example {n : ℕ} (hn : 1 < n) :
    Ω (maxProperFactor n) = Ω n - 1 := by
  have h := (MONSTER_THEOREM_CERTIFICATE hn).leastPrimePeel hn
  rcases h with ⟨_, _, _, _, hrank, _⟩
  exact hrank

example {n : ℕ} (hn : 1 < n) :
    Ω (leastPrimeCoatom n) = Ω n - 1 := by
  have h := (MONSTER_THEOREM_CERTIFICATE hn).greatestPrimePeel hn
  rcases h with ⟨_, _, _, _, hrank, _⟩
  exact hrank

example {n : ℕ} (hn : 1 < n) :
    Nonempty (WellFoundedMultiplicativeBVDescentWitness n) := by
  exact (MONSTER_THEOREM_CERTIFICATE hn).multiplicativeBVDescent.2.2 hn

example {n : ℕ} (hn : 1 < n) :
    (leastPeelPath hn).residuals.head? = some n :=
  (leastPeelPath hn).starts_at

example {n : ℕ} (hn : 1 < n) :
    (greatestPeelPath hn).residuals.head? = some n :=
  (greatestPeelPath hn).starts_at

example {n : ℕ} (hn : 1 < n) :
    (leastPeelPath hn).residuals.getLast? = some 1 :=
  (leastPeelPath hn).ends_at

example {n : ℕ} (hn : 1 < n) :
    (greatestPeelPath hn).residuals.getLast? = some 1 :=
  (greatestPeelPath hn).ends_at

example {n : ℕ} (hn : 1 < n) :
    (leastPeelPath hn).variation = Ω n := by
  exact PeelPath.variation_eq_omega _

example {n : ℕ} (hn : 1 < n) :
    (greatestPeelPath hn).variation = Ω n := by
  exact PeelPath.variation_eq_omega _

example {n : ℕ} (hn : 1 < n) :
    (leastPeelPath hn).steps.length = Ω n := by
  exact PeelPath.steps_length _

example {n : ℕ} (hn : 1 < n) :
    (greatestPeelPath hn).steps.length = Ω n := by
  exact PeelPath.steps_length _

example {n : ℕ} (hn : 1 < n) {step : MultiplicativePeelStep}
    (hstep : step ∈ (leastPeelPath hn).steps) :
    step.factor.Prime ∧ step.factor * step.next = step.current := by
  exact ⟨PeelPath.step_factor_prime _ hstep,
    PeelPath.step_equation _ hstep⟩

example {n : ℕ} (hn : 1 < n) {step : MultiplicativePeelStep}
    (hstep : step ∈ (leastWellFoundedPeelPath hn).path.steps) :
    0 < step.next ∧
      step.next < step.current ∧
      Ω step.next = Ω step.current - 1 := by
  exact ⟨(leastWellFoundedPeelPath hn).next_positive step hstep,
    (leastWellFoundedPeelPath hn).strict_descent step hstep,
    (leastWellFoundedPeelPath hn).rank_descent step hstep⟩

example {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterCertificate n :=
  MONSTER_THEOREM_CERTIFICATE hn

example {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterPackage n :=
  MONSTER_THEOREM_DIRECT hn

example {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterPackage n :=
  MONSTER_THEOREM hn

end ConcreteWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.suffixProducts
#check @FactorExtrema.Monster.IsMultiplicativePeel
#check @FactorExtrema.Monster.MultiplicativePeelStep
#check @FactorExtrema.Monster.peelSteps
#check @FactorExtrema.Monster.suffixProducts_getLast?_eq_one
#check @FactorExtrema.Monster.factor_mem_of_mem_peelSteps
#check @FactorExtrema.Monster.mem_suffixProducts_dvd_prod
#check @FactorExtrema.Monster.suffixProducts_isMultiplicativePeel
#check @FactorExtrema.Monster.PeelPath
#check @FactorExtrema.Monster.PeelPath.steps
#check @FactorExtrema.Monster.PeelPath.steps_length
#check @FactorExtrema.Monster.PeelPath.step_factor_prime
#check @FactorExtrema.Monster.PeelPath.step_equation
#check @FactorExtrema.Monster.leastPeelPath
#check @FactorExtrema.Monster.greatestPeelPath
#check @FactorExtrema.Monster.MultiplicativeBVDescentWitness
#check @FactorExtrema.Monster.multiplicativeBVDescentWitness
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
#check @FactorExtrema.Monster.ArithmeticGeometrySpectralBridge
#check @FactorExtrema.Monster.CollapseCoordinates
#check @FactorExtrema.Monster.collapseCoordinates
#check @FactorExtrema.Monster.LeastPrimePeelStatement
#check @FactorExtrema.Monster.GreatestPrimePeelStatement
#check @FactorExtrema.Monster.MultiplicativeBVDescentStatement
#check @FactorExtrema.Monster.ArithmeticGeometrySpectralStatement
#check @FactorExtrema.Monster.ExplicitCollapseStatement
#check @FactorExtrema.Monster.LEAST_PRIME_PEEL_GATE_PROOF
#check @FactorExtrema.Monster.GREATEST_PRIME_PEEL_GATE_PROOF
#check @FactorExtrema.Monster.MULTIPLICATIVE_BV_DESCENT_GATE_PROOF
#check @FactorExtrema.Monster.ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF
#check @FactorExtrema.Monster.EXPLICIT_COLLAPSE_GATE_PROOF
#check @FactorExtrema.Monster.ConcreteMonsterPackage
#check @FactorExtrema.Monster.ConcreteMonsterCertificate
#check @FactorExtrema.Monster.MONSTER_THEOREM_DIRECT
#check @FactorExtrema.Monster.MONSTER_THEOREM_CERTIFICATE
#check @FactorExtrema.Monster.MONSTER_THEOREM
#check @FactorExtrema.Monster.MONSTER_THEOREM_CONCRETE

#print axioms FactorExtrema.Monster.suffixProducts_getLast?_eq_one
#print axioms FactorExtrema.Monster.factor_mem_of_mem_peelSteps
#print axioms FactorExtrema.Monster.mem_suffixProducts_dvd_prod
#print axioms FactorExtrema.Monster.suffixProducts_isMultiplicativePeel
#print axioms FactorExtrema.Monster.PeelPath.steps_length
#print axioms FactorExtrema.Monster.PeelPath.step_factor_prime
#print axioms FactorExtrema.Monster.PeelPath.step_equation
#print axioms FactorExtrema.Monster.leastPeelPath
#print axioms FactorExtrema.Monster.greatestPeelPath
#print axioms FactorExtrema.Monster.multiplicativeBVDescentWitness
#print axioms FactorExtrema.Monster.primeList_prod_pos
#print axioms FactorExtrema.Monster.peelSteps_currents_append_one
#print axioms FactorExtrema.Monster.peelStep_next_pos_of_prime_factors
#print axioms FactorExtrema.Monster.peelStep_next_lt_current_of_prime_factors
#print axioms FactorExtrema.Monster.peelStep_rank_drop_of_prime_factors
#print axioms FactorExtrema.Monster.wellFoundedPeelPath
#print axioms FactorExtrema.Monster.leastWellFoundedPeelPath
#print axioms FactorExtrema.Monster.greatestWellFoundedPeelPath
#print axioms FactorExtrema.Monster.wellFoundedMultiplicativeBVDescentWitness
#print axioms FactorExtrema.Monster.LEAST_PRIME_PEEL_GATE_PROOF
#print axioms FactorExtrema.Monster.GREATEST_PRIME_PEEL_GATE_PROOF
#print axioms FactorExtrema.Monster.MULTIPLICATIVE_BV_DESCENT_GATE_PROOF
#print axioms FactorExtrema.Monster.ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF
#print axioms FactorExtrema.Monster.EXPLICIT_COLLAPSE_GATE_PROOF
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_DIRECT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_CERTIFICATE
#print axioms FactorExtrema.Monster.MONSTER_THEOREM
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_CONCRETE
