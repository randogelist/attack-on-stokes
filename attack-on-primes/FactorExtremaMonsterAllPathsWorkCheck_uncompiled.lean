import FactorExtremaMonsterAllPaths_uncompiled

/-!
# Uncompiled work check for the all-path Monster root

This target forces elaboration of the arbitrary-path orbit certificate, the
canonical endpoint uniqueness bridges, the universal all-path root, and the
strongest prepared terminal package.

The filename is deliberately marked `_uncompiled`.  No native Lean or Lake
execution has been performed for this source.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace Monster
namespace AllPathsWorkCheck

example {n : ℕ} (path : PeelPath n) :
    List.Perm path.factors (Stripping.ascendingFactors n) :=
  (MONSTER_THEOREM_ANY_PEEL_PATH path).factorsPermAscending

example {n : ℕ} (path : PeelPath n) :
    List.Perm path.factors (Stripping.descendingFactors n) :=
  (MONSTER_THEOREM_ANY_PEEL_PATH path).factorsPermDescending

example {n : ℕ} (path : PeelPath n) :
    path.residuals = suffixProducts path.factors :=
  (MONSTER_THEOREM_ANY_PEEL_PATH path).residualNormalForm

example {n : ℕ} (path : PeelPath n) :
    path.variation = Ω n ∧ path.steps.length = Ω n := by
  have h := MONSTER_THEOREM_ANY_PEEL_PATH path
  exact ⟨h.variationEqRank, h.stepCountEqRank⟩

example {n : ℕ} (path : PeelPath n) :
    ∀ step ∈ path.steps,
      step.factor.Prime ∧
      step.factor * step.next = step.current ∧
      0 < step.next ∧
      step.next < step.current ∧
      Ω step.next = Ω step.current - 1 := by
  intro step hstep
  have h := MONSTER_THEOREM_ANY_PEEL_PATH path
  exact ⟨h.everyStepPrime step hstep,
    h.everyStepEquation step hstep,
    h.everyStepNextPositive step hstep,
    h.everyStepStrict step hstep,
    h.everyStepRankDrop step hstep⟩

example {n : ℕ} (hn : 1 < n) (path : PeelPath n)
    (hsorted : path.factors.SortedLE) :
    path = leastPeelPath hn :=
  MONSTER_THEOREM_ASCENDING_PEEL_PATH_UNIQUE hn path hsorted

example {n : ℕ} (hn : 1 < n) (path : PeelPath n)
    (hsorted : path.factors.SortedGE) :
    path = greatestPeelPath hn :=
  MONSTER_THEOREM_DESCENDING_PEEL_PATH_UNIQUE hn path hsorted

example {n : ℕ} (hn : 1 < n) (path : WellFoundedPeelPath n)
    (hsorted : path.path.factors.SortedLE) :
    path = leastWellFoundedPeelPath hn :=
  MONSTER_THEOREM_ASCENDING_WELL_FOUNDED_PATH_UNIQUE hn path hsorted

example {n : ℕ} (hn : 1 < n) (path : WellFoundedPeelPath n)
    (hsorted : path.path.factors.SortedGE) :
    path = greatestWellFoundedPeelPath hn :=
  MONSTER_THEOREM_DESCENDING_WELL_FOUNDED_PATH_UNIQUE hn path hsorted

example : UniversalPeelPathOrbitTheory :=
  MONSTER_THEOREM_ALL_PEEL_PATHS_UNIVERSAL_ROOT

example : MonsterAllPathsTerminalPackage :=
  MONSTER_THEOREM_ALL_PATHS_TERMINAL_ROOT

example : MonsterExpandedTerminalPackage := by
  have h := MONSTER_THEOREM_ALL_PATHS_TERMINAL_ROOT
  exact h.expandedTerminal

end AllPathsWorkCheck
end Monster
end FactorExtrema

#check @FactorExtrema.Monster.PeelPathOrbitCertificate
#check @FactorExtrema.Monster.peelPathOrbitCertificate
#check @FactorExtrema.Monster.MONSTER_THEOREM_ANY_PEEL_PATH
#check @FactorExtrema.Monster.MONSTER_THEOREM_ASCENDING_PEEL_PATH_UNIQUE
#check @FactorExtrema.Monster.MONSTER_THEOREM_DESCENDING_PEEL_PATH_UNIQUE
#check @FactorExtrema.Monster.MONSTER_THEOREM_ASCENDING_WELL_FOUNDED_PATH_UNIQUE
#check @FactorExtrema.Monster.MONSTER_THEOREM_DESCENDING_WELL_FOUNDED_PATH_UNIQUE
#check @FactorExtrema.Monster.UniversalPeelPathOrbitTheory
#check @FactorExtrema.Monster.MONSTER_THEOREM_ALL_PEEL_PATHS_UNIVERSAL_ROOT
#check @FactorExtrema.Monster.MonsterAllPathsTerminalPackage
#check @FactorExtrema.Monster.MONSTER_THEOREM_ALL_PATHS_TERMINAL_ROOT

#print axioms FactorExtrema.Monster.peelPathOrbitCertificate
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_ANY_PEEL_PATH
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_ASCENDING_PEEL_PATH_UNIQUE
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_DESCENDING_PEEL_PATH_UNIQUE
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_ASCENDING_WELL_FOUNDED_PATH_UNIQUE
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_DESCENDING_WELL_FOUNDED_PATH_UNIQUE
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_ALL_PEEL_PATHS_UNIVERSAL_ROOT
#print axioms FactorExtrema.Monster.MONSTER_THEOREM_ALL_PATHS_TERMINAL_ROOT
