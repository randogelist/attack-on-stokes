import RHRedPrimeRoot.main

/-! Native interface checks for the root predicate, quantifiers, concrete
base, original data input and final receiver. These diagnostics are part
of the package target. The window itself has no dependency on this file. -/

assert_not_exists WeakPNT_AP RHRedWeakPNT.fixed_level RHRedWeakPNT.uniform_WeakPNT_AP
assert_not_exists RHRedWeakPNT.prime_window RHRedWeakPNT.data_of_uniform RHRedWeakPNT.radialRH

namespace RHRedPrimeRoot.Checks
open Filter PrimeSeedAdmissibility

example (p : ℕ) : IsPrimeRoot p ↔
    p.Prime ∧ 3 ≤ p ∧ ¬ ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ primeStep r = p := Iff.rfl

example (M : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∃ H : ℝ, 0 < H ∧ ∀ A : ℕ, ∀ᶠ U : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      ((M ^ k : ℕ) : ℝ) ≤ U ^ A →
      ∃ p : ℕ, IsPrimeRoot p ∧ p ≡ 1 [MOD M ^ k] ∧
        U < Real.log p ∧ Real.log p ≤ U + H :=
  fixed_log_root_window M hM

example (M A : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k → ((M ^ k : ℕ) : ℝ) ≤ W ^ A →
      ∀ U : ℝ, W ≤ U → ∃ p : ℕ, IsPrimeRoot p ∧ p ≡ 1 [MOD M ^ k] ∧
        U < Real.log p ∧ Real.log p ≤ U + W :=
  uniform_prime_root_window M A hM

-- The smallest base and exponent give q = 16. Taking A = 1 makes
-- the modulus condition automatic once W reaches 16.
example : ∀ᶠ W : ℝ in atTop, ∀ U : ℝ, W ≤ U →
    ∃ p : ℕ, IsPrimeRoot p ∧ p ≡ 1 [MOD 16] ∧
      U < Real.log p ∧ Real.log p ≤ U + W := by
  filter_upwards [uniform_prime_root_window 4 1 dvd_rfl,
    eventually_ge_atTop (16 : ℝ)] with W hw hW U hU
  exact hw 2 (by decide) (by norm_num <;> exact hW) U hU

example (d : Nat.Primes) (A : ℕ) :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k →
      (((18480 * d.val) ^ k : ℕ) : ℝ) ≤ W ^ A →
      ∀ U : ℝ, W ≤ U → ∃ p : ℕ, IsPrimeRoot p ∧ p ≡ 1 [MOD (18480 * d.val) ^ k] ∧
        U < Real.log p ∧ Real.log p ≤ U + W := by
  letI : NeZero d.val := ⟨d.property.ne_zero⟩
  exact uniform_prime_root_window (18480 * d.val) A (dvd_mul_of_dvd_left (by decide : 4 ∣ 18480) _)

example (M A : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ W : ℝ in atTop, ∀ k > 1, M ^ k ≤ W ^ A → ∀ U ∈ Set.Icc W (W ^ A),
      ∃ p, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧ Real.log p ∈ Set.Icc U (U + W) :=
  prime_window M A hM

example : RHInterchange.FixedPrimeBound := RHRedPrimeRoot.fixedBound
example : _root_.RiemannHypothesis := RHRedPrimeRoot.radialRH

end RHRedPrimeRoot.Checks

#print axioms RHRedPrimeRoot.uniform_prime_root_window
#print axioms RHRedPrimeRoot.radialRH
