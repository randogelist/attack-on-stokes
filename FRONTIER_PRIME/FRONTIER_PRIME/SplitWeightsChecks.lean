import FRONTIER_PRIME.SplitWeights

/-! Independent work check for the finite one-dimensional sieve. -/
open FrontierPrime

example : SplitDiagonalData := FRONTIER_PRIME_SPLIT_DIAGONAL
example : SplitWeights := FRONTIER_PRIME_SPLIT_WEIGHTS

example : ∃ A : ℝ, 1 ≤ A ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ m : ℕ, eligible X m → ∃ p : Plan X,
      (∀ d ∈ p.D, goodIndex m p.level d) ∧
      splitScale X m * sieveForm p.D p.w splitDensity ≤ A * splitCost X m :=
  FRONTIER_PRIME_SPLIT_WEIGHTS

#check FrontierPrime.SW.split_mass_bound
#check FrontierPrime.SW.split_plan_form
#check FrontierPrime.SW.plan_mass
#print axioms FrontierPrime.FRONTIER_PRIME_SPLIT_DIAGONAL
#print axioms FrontierPrime.FRONTIER_PRIME_SPLIT_WEIGHTS
