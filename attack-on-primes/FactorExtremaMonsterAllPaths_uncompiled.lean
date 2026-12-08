import FactorExtremaMonsterExpanded_uncompiled

/-!
# Every factor-extrema peel path is a well-founded permutation orbit

The existing canonical layer proves uniqueness at the two monotone endpoints.
This extension records the stronger order-independent statement: every
`PeelPath n`, regardless of factor order, has the canonical prime-factor
multiset, its residual chain is forced by that order, its variation and step
count are exactly `Ω n`, and every transition is prime-labelled, positive,
strictly decreasing, and lowers `Ω` by one.

The monotone endpoint theorems then identify ascending and descending paths,
including their well-founded certificates, with the canonical least-first and
greatest-first objects.

The filename is deliberately marked `_uncompiled`.  Prepared source is not a
native work pass, final certification, database admission, published binary,
or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster

/-- Order-independent certificate for one arbitrary multiplicative peel path. -/
structure PeelPathOrbitCertificate {n : ℕ} (path : PeelPath n) : Prop where
  factorsPermAscending :
    List.Perm path.factors (Stripping.ascendingFactors n)
  factorsPermDescending :
    List.Perm path.factors (Stripping.descendingFactors n)
  residualNormalForm :
    path.residuals = suffixProducts path.factors
  variationEqRank :
    path.variation = Ω n
  stepCountEqRank :
    path.steps.length = Ω n
  everyStepPrime :
    ∀ step ∈ path.steps, step.factor.Prime
  everyStepEquation :
    ∀ step ∈ path.steps,
      step.factor * step.next = step.current
  everyStepNextPositive :
    ∀ step ∈ path.steps, 0 < step.next
  everyStepStrict :
    ∀ step ∈ path.steps, step.next < step.current
  everyStepRankDrop :
    ∀ step ∈ path.steps,
      Ω step.next = Ω step.current - 1

/-- Construct the complete orbit certificate for an arbitrary existing path. -/
def peelPathOrbitCertificate {n : ℕ} (path : PeelPath n) :
    PeelPathOrbitCertificate path where
  factorsPermAscending :=
    primeFactorList_perm_ascending path.factors_prod path.factors_prime
  factorsPermDescending :=
    primeFactorList_perm_descending path.factors_prod path.factors_prime
  residualNormalForm := path.residuals_eq
  variationEqRank := path.variation_eq_omega
  stepCountEqRank := path.steps_length
  everyStepPrime := by
    intro step hstep
    exact path.step_factor_prime hstep
  everyStepEquation := by
    intro step hstep
    exact path.step_equation hstep
  everyStepNextPositive := by
    intro step hstep
    exact (wellFoundedPeelPath path).next_positive step hstep
  everyStepStrict := by
    intro step hstep
    exact (wellFoundedPeelPath path).strict_descent step hstep
  everyStepRankDrop := by
    intro step hstep
    exact (wellFoundedPeelPath path).rank_descent step hstep

/-- Pointwise all-path theorem. -/
theorem MONSTER_THEOREM_ANY_PEEL_PATH {n : ℕ} (path : PeelPath n) :
    PeelPathOrbitCertificate path :=
  peelPathOrbitCertificate path

/-- Every ascending-sorted peel path is the canonical least-prime-first path as
a complete object. -/
theorem MONSTER_THEOREM_ASCENDING_PEEL_PATH_UNIQUE {n : ℕ}
    (hn : 1 < n) (path : PeelPath n)
    (hsorted : path.factors.SortedLE) :
    path = leastPeelPath hn := by
  refine sortedLE_peelPath_unique path (leastPeelPath hn) hsorted ?_
  change (Stripping.ascendingFactors n).SortedLE
  exact Stripping.ascendingFactors_sorted n

/-- Every descending-sorted peel path is the canonical greatest-prime-first
path as a complete object. -/
theorem MONSTER_THEOREM_DESCENDING_PEEL_PATH_UNIQUE {n : ℕ}
    (hn : 1 < n) (path : PeelPath n)
    (hsorted : path.factors.SortedGE) :
    path = greatestPeelPath hn := by
  refine sortedGE_peelPath_unique path (greatestPeelPath hn) hsorted ?_
  change (Stripping.descendingFactors n).SortedGE
  exact Stripping.descendingFactors_sorted n

/-- Every ascending-sorted well-founded certificate is the canonical
least-prime-first well-founded certificate. -/
theorem MONSTER_THEOREM_ASCENDING_WELL_FOUNDED_PATH_UNIQUE {n : ℕ}
    (hn : 1 < n) (path : WellFoundedPeelPath n)
    (hsorted : path.path.factors.SortedLE) :
    path = leastWellFoundedPeelPath hn := by
  refine sortedLE_wellFoundedPeelPath_unique path
    (leastWellFoundedPeelPath hn) hsorted ?_
  change (Stripping.ascendingFactors n).SortedLE
  exact Stripping.ascendingFactors_sorted n

/-- Every descending-sorted well-founded certificate is the canonical
greatest-prime-first well-founded certificate. -/
theorem MONSTER_THEOREM_DESCENDING_WELL_FOUNDED_PATH_UNIQUE {n : ℕ}
    (hn : 1 < n) (path : WellFoundedPeelPath n)
    (hsorted : path.path.factors.SortedGE) :
    path = greatestWellFoundedPeelPath hn := by
  refine sortedGE_wellFoundedPeelPath_unique path
    (greatestWellFoundedPeelPath hn) hsorted ?_
  change (Stripping.descendingFactors n).SortedGE
  exact Stripping.descendingFactors_sorted n

/-- Universal all-path orbit theory. -/
def UniversalPeelPathOrbitTheory : Prop :=
  ∀ (n : ℕ) (path : PeelPath n), PeelPathOrbitCertificate path

/-- Zero-input root asserting the orbit certificate for every existing path. -/
theorem MONSTER_THEOREM_ALL_PEEL_PATHS_UNIVERSAL_ROOT :
    UniversalPeelPathOrbitTheory := by
  intro n path
  exact MONSTER_THEOREM_ANY_PEEL_PATH path

/-- Terminal package combining the expanded pointwise/universal Monster theorem
with the order-independent classification of every peel path. -/
structure MonsterAllPathsTerminalPackage : Prop where
  expandedTerminal : MonsterExpandedTerminalPackage
  allPaths : UniversalPeelPathOrbitTheory

/-- Strongest prepared zero-input root in the current factor-extrema chain. -/
theorem MONSTER_THEOREM_ALL_PATHS_TERMINAL_ROOT :
    MonsterAllPathsTerminalPackage where
  expandedTerminal := MONSTER_THEOREM_EXPANDED_TERMINAL_ROOT
  allPaths := MONSTER_THEOREM_ALL_PEEL_PATHS_UNIVERSAL_ROOT

end Monster
end FactorExtrema
