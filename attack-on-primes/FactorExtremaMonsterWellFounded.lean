import FactorExtremaMonsterSemantics

/-!
# Strict well-founded factor-extrema Monster descent

This module strengthens the finite multiplicative peeling semantics with the
remaining local transition facts:

* the recorded step currents reconstruct the residual list exactly;
* every next residual is positive;
* every step is strictly decreasing;
* every step lowers `Ω` by exactly one.

The layer remains receiver-free. It imports the direct semantic objects, not
the generic `MonsterSpecification` or any gate typeclass.

Prepared source is not a native work pass or final certification.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster

/-- A list of prime natural numbers has strictly positive product. -/
theorem primeList_prod_pos (factors : List ℕ) :
    (∀ p ∈ factors, p.Prime) → 0 < factors.prod := by
  induction factors with
  | nil =>
      intro _
      simp
  | cons p ps ih =>
      intro hprime
      have hp : p.Prime := hprime p List.mem_cons_self
      have hps : ∀ q ∈ ps, q.Prime := by
        intro q hq
        exact hprime q (List.mem_cons_of_mem p hq)
      have htail : 0 < ps.prod := ih hps
      simpa using Nat.mul_pos hp.pos htail

/-- Step currents, followed by the terminal `1`, are exactly the residual
suffix-product chain. -/
@[simp] theorem peelSteps_currents_append_one (factors : List ℕ) :
    (peelSteps factors).map (fun step => step.current) ++ [1] =
      suffixProducts factors := by
  induction factors with
  | nil =>
      simp [peelSteps, suffixProducts]
  | cons p ps ih =>
      simp [peelSteps, suffixProducts, ih]

/-- Every next residual in a prime-labelled peel is positive. -/
theorem peelStep_next_pos_of_prime_factors (factors : List ℕ) :
    (∀ p ∈ factors, p.Prime) →
      ∀ {step : MultiplicativePeelStep},
        step ∈ peelSteps factors → 0 < step.next := by
  induction factors with
  | nil =>
      intro _ step hstep
      simp [peelSteps] at hstep
  | cons p ps ih =>
      intro hprime step hstep
      simp only [peelSteps, List.mem_cons] at hstep
      rcases hstep with hhead | htail
      · subst step
        exact primeList_prod_pos ps (by
          intro q hq
          exact hprime q (List.mem_cons_of_mem p hq))
      · exact ih
          (by
            intro q hq
            exact hprime q (List.mem_cons_of_mem p hq))
          htail

/-- Every prime-labelled multiplicative peel is strictly decreasing. -/
theorem peelStep_next_lt_current_of_prime_factors (factors : List ℕ) :
    (∀ p ∈ factors, p.Prime) →
      ∀ {step : MultiplicativePeelStep},
        step ∈ peelSteps factors → step.next < step.current := by
  induction factors with
  | nil =>
      intro _ step hstep
      simp [peelSteps] at hstep
  | cons p ps ih =>
      intro hprime step hstep
      simp only [peelSteps, List.mem_cons] at hstep
      rcases hstep with hhead | htail
      · subst step
        have hp : p.Prime := hprime p List.mem_cons_self
        have hnext : 0 < ps.prod :=
          primeList_prod_pos ps (by
            intro q hq
            exact hprime q (List.mem_cons_of_mem p hq))
        exact lt_mul_of_one_lt_left hnext hp.one_lt
      · exact ih
          (by
            intro q hq
            exact hprime q (List.mem_cons_of_mem p hq))
          htail

/-- Each prime peel lowers the multiplicity rank `Ω` by exactly one. -/
theorem peelStep_rank_drop_of_prime_factors (factors : List ℕ)
    (hprime : ∀ p ∈ factors, p.Prime)
    {step : MultiplicativePeelStep}
    (hstep : step ∈ peelSteps factors) :
    Ω step.next = Ω step.current - 1 := by
  have hp : step.factor.Prime :=
    hprime step.factor (factor_mem_of_mem_peelSteps hstep)
  have hnext : 0 < step.next :=
    peelStep_next_pos_of_prime_factors factors hprime hstep
  have hmul :=
    ArithmeticFunction.cardFactors_mul hp.ne_zero hnext.ne'
  rw [step.factor_mul_next] at hmul
  rw [ArithmeticFunction.cardFactors_apply_prime hp] at hmul
  omega

/-- A complete peel path with explicit residual alignment, positivity, strict
descent, and exact rank descent at every recorded transition. -/
structure WellFoundedPeelPath (n : ℕ) where
  path : PeelPath n
  residual_alignment :
    path.residuals =
      path.steps.map (fun step => step.current) ++ [1]
  next_positive :
    ∀ step ∈ path.steps, 0 < step.next
  strict_descent :
    ∀ step ∈ path.steps, step.next < step.current
  rank_descent :
    ∀ step ∈ path.steps,
      Ω step.next = Ω step.current - 1

/-- Every existing prime-labelled `PeelPath` has the strict well-founded
certificate. -/
def wellFoundedPeelPath {n : ℕ} (path : PeelPath n) :
    WellFoundedPeelPath n where
  path := path
  residual_alignment := by
    rw [path.residuals_eq]
    exact (peelSteps_currents_append_one path.factors).symm
  next_positive := by
    intro step hstep
    exact peelStep_next_pos_of_prime_factors path.factors
      path.factors_prime
      (by simpa [PeelPath.steps] using hstep)
  strict_descent := by
    intro step hstep
    exact peelStep_next_lt_current_of_prime_factors path.factors
      path.factors_prime
      (by simpa [PeelPath.steps] using hstep)
  rank_descent := by
    intro step hstep
    exact peelStep_rank_drop_of_prime_factors path.factors
      path.factors_prime
      (by simpa [PeelPath.steps] using hstep)

/-- Strict least-prime-first descent. -/
def leastWellFoundedPeelPath {n : ℕ} (hn : 1 < n) :
    WellFoundedPeelPath n :=
  wellFoundedPeelPath (leastPeelPath hn)

/-- Strict greatest-prime-first descent. -/
def greatestWellFoundedPeelPath {n : ℕ} (hn : 1 < n) :
    WellFoundedPeelPath n :=
  wellFoundedPeelPath (greatestPeelPath hn)

/-- The earlier two-direction bounded-descent witness together with strict
well-founded certificates for its two canonical paths. -/
structure WellFoundedMultiplicativeBVDescentWitness (n : ℕ) where
  base : MultiplicativeBVDescentWitness n
  least : WellFoundedPeelPath n
  greatest : WellFoundedPeelPath n
  least_path_eq : least.path = base.leastPath
  greatest_path_eq : greatest.path = base.greatestPath

/-- Canonical strict two-direction multiplicative descent. -/
def wellFoundedMultiplicativeBVDescentWitness {n : ℕ} (hn : 1 < n) :
    WellFoundedMultiplicativeBVDescentWitness n where
  base := multiplicativeBVDescentWitness hn
  least := leastWellFoundedPeelPath hn
  greatest := greatestWellFoundedPeelPath hn
  least_path_eq := rfl
  greatest_path_eq := rfl

end Monster
end FactorExtrema
