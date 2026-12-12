import KTheta6N.Spine.N3HighPairs
import KTheta6N.Spine.LMiddleResidues

/-! Candidate high-prime assembly. The late sub-band is supplied by
N3HighPairs. The first three strip bounds remain explicit hypotheses. -/

open Filter
namespace KTheta.NextThree.HighAssembly
noncomputable section

def FirstBudget : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 3*n < p → p ≤ 4*n →
    Apery.GV p (Family.delta n)
      ((-7 * Normalization.Profile.highPoleCount n p +
        5 * Normalization.Profile.protectedHighPoleCount n p - 6 -
          Normalization.Profile.highCorner n p : ℤ) : ℚ)

def SecondBudget : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 4*n < p → 3*p ≤ 16*n →
    Apery.GV p (Family.delta n) (HighFrontier.secondCost n p : ℚ)

def ThirdBudget : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 3*p > 16*n → p ≤ 8*n →
    Apery.GV p (Family.delta n)
      ((-1 - 7*(8*(n : ℤ)-(p : ℤ)) +
        5*min (n : ℤ) (8*(n : ℤ)-(p : ℤ)) : ℤ) : ℚ)

/-- No late-band hypothesis remains in the high-prime assembly. -/
theorem highCoefficients_of_three_budgets
    (hfirst : FirstBudget) (hsecond : SecondBudget) (hthird : ThirdBudget) :
    CustomChain.HighCoefficients := by
  apply HighFrontier.highCoefficients_of_strip_budgets hfirst hsecond hthird
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  intro p hp hlate i j
  letI : Fact p.Prime := ⟨hp⟩
  exact NextThree.HighPairs.pencil_integral n p hn hlate i j

/-- The explicit remaining assumptions, including all three high strips,
give the target via the already audited three-input implication. -/
theorem irrational_of_three_budgets_and_two_inputs
    (hfirst : FirstBudget) (hsecond : SecondBudget) (hthird : ThirdBudget)
    (hconfig : CustomChain.Arch.FrozenConfigurationBound 0 (-Phase3.Arch.capEnergy))
    (hmiddleRate : RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ))) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  Large.MiddleResidues.irrational_of_three_inputs
    (highCoefficients_of_three_budgets hfirst hsecond hthird) hconfig hmiddleRate

end
end KTheta.NextThree.HighAssembly
