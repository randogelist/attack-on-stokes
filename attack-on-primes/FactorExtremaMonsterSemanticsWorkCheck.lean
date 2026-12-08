import FactorExtremaMonsterSemantics

/-!
# Isolated work check for factor-extrema Monster semantics

This target isolates the explicit divisor-valued peeling machinery from the
five-gate theorem assembly.  It checks the residual chain, terminal value,
prime-labelled transition equations, exact step count, exact variation, and
both canonical orderings.

There are no dummy gates in this module.  Native success is a scoped work pass,
not final certification or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster
namespace SemanticsWorkCheck

example (factors : List ℕ) :
    (suffixProducts factors).head? = some factors.prod :=
  suffixProducts_head?_eq_prod factors

example (factors : List ℕ) :
    (suffixProducts factors).getLast? = some 1 :=
  suffixProducts_getLast?_eq_one factors

example (factors : List ℕ) :
    (peelSteps factors).length = factors.length :=
  peelSteps_length factors

example {n : ℕ} (hn : 1 < n) :
    (leastPeelPath hn).residuals.head? = some n ∧
      (leastPeelPath hn).residuals.getLast? = some 1 :=
  ⟨(leastPeelPath hn).starts_at, (leastPeelPath hn).ends_at⟩

example {n : ℕ} (hn : 1 < n) :
    (greatestPeelPath hn).residuals.head? = some n ∧
      (greatestPeelPath hn).residuals.getLast? = some 1 :=
  ⟨(greatestPeelPath hn).starts_at, (greatestPeelPath hn).ends_at⟩

example {n : ℕ} (hn : 1 < n) :
    (leastPeelPath hn).variation = Ω n ∧
      (leastPeelPath hn).steps.length = Ω n :=
  ⟨PeelPath.variation_eq_omega _, PeelPath.steps_length _⟩

example {n : ℕ} (hn : 1 < n) :
    (greatestPeelPath hn).variation = Ω n ∧
      (greatestPeelPath hn).steps.length = Ω n :=
  ⟨PeelPath.variation_eq_omega _, PeelPath.steps_length _⟩

example {n : ℕ} (hn : 1 < n) {step : MultiplicativePeelStep}
    (hstep : step ∈ (leastPeelPath hn).steps) :
    step.factor.Prime ∧ step.factor * step.next = step.current :=
  ⟨PeelPath.step_factor_prime _ hstep,
    PeelPath.step_equation _ hstep⟩

example {n : ℕ} (hn : 1 < n) :
    Nonempty (MultiplicativeBVDescentWitness n) :=
  ⟨multiplicativeBVDescentWitness hn⟩

end SemanticsWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.suffixProducts
#check @FactorExtrema.Monster.IsMultiplicativePeel
#check @FactorExtrema.Monster.MultiplicativePeelStep
#check @FactorExtrema.Monster.peelSteps
#check @FactorExtrema.Monster.PeelPath
#check @FactorExtrema.Monster.PeelPath.steps
#check @FactorExtrema.Monster.leastPeelPath
#check @FactorExtrema.Monster.greatestPeelPath
#check @FactorExtrema.Monster.MultiplicativeBVDescentWitness
#check @FactorExtrema.Monster.multiplicativeBVDescentWitness
#check @FactorExtrema.Monster.ArithmeticGeometrySpectralBridge
#check @FactorExtrema.Monster.CollapseCoordinates
#check @FactorExtrema.Monster.collapseCoordinates

#print axioms FactorExtrema.Monster.suffixProducts_length
#print axioms FactorExtrema.Monster.suffixProducts_head?_eq_prod
#print axioms FactorExtrema.Monster.suffixProducts_getLast?_eq_one
#print axioms FactorExtrema.Monster.peelSteps_length
#print axioms FactorExtrema.Monster.factor_mem_of_mem_peelSteps
#print axioms FactorExtrema.Monster.mem_suffixProducts_dvd_prod
#print axioms FactorExtrema.Monster.suffixProducts_isMultiplicativePeel
#print axioms FactorExtrema.Monster.PeelPath.steps_length
#print axioms FactorExtrema.Monster.PeelPath.step_factor_prime
#print axioms FactorExtrema.Monster.PeelPath.step_equation
#print axioms FactorExtrema.Monster.leastPeelPath
#print axioms FactorExtrema.Monster.greatestPeelPath
#print axioms FactorExtrema.Monster.multiplicativeBVDescentWitness
