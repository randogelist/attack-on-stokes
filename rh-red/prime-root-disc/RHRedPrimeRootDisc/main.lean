import RHRedPrimeRootDisc.Compare

/-!
The selected endpoint is Compare.discRH itself. No wrapper declaration
is added to the single-theorem measurement. Check the growing range
independently of the receiver's restriction U ≤ W ^ A.
-/

namespace RHRedPrimeRootDisc

open Filter PrimeSeedAdmissibility

example (M A : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k → ((M ^ k : ℕ) : ℝ) ≤ W ^ A →
      ∀ U : ℝ, W ≤ U → ∃ p : ℕ, IsPrimeRoot p ∧ p ≡ 1 [MOD M ^ k] ∧
        U < Real.log p ∧ Real.log p ≤ U + W :=
  uniform_prime_root_window M A hM

example : RHRed.ThickTransfer.Supply := data_of_uniform
example : RHRed.ThickTransfer.Supply := data_of_ordinary
example : RHInterchange.FixedPrimeBound := Compare.discRH.Bound
example : _root_.RiemannHypothesis := Compare.discRH

#print axioms RHRedPrimeRootDisc.disc_mass
#print axioms RHRedPrimeRootDisc.uniform_prime_root_window
#print axioms RHRedPrimeRootDisc.Compare.discRH

end RHRedPrimeRootDisc
