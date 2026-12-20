import RHRedWeakPNT.main

/-! Interface tests for the assigned native worker. The standalone
uniformity statement is written out to pin the quantifier order. -/

namespace RHRedWeakPNT.Checks
open Filter

example (M A : ℕ) [NeZero M] (hM : 4 ∣ M) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      ((M ^ k : ℕ) : ℝ) ≤ Real.log x ^ A →
      ∀ a : ℕ, a.Coprime M → a < M ^ k →
        |((M ^ k).totient : ℝ) * psiAP (M ^ k) a x - x| ≤ ε * x :=
  uniform_WeakPNT_AP M A hM ε hε

-- The case M = 4 requires the M² base to retain characters of conductor 8.
example (A : ℕ) : UniformAP thetaAP 4 A :=
  uniform_theta_AP 4 A dvd_rfl

example (d : Nat.Primes) (A : ℕ) :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k →
      (((18480 * d.val) ^ k : ℕ) : ℝ) ≤ W ^ A →
      ∀ U : ℝ, W ≤ U → ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD (18480 * d.val) ^ k] ∧
        U < Real.log p ∧ Real.log p ≤ U + Real.log 2 := by
  letI : NeZero d.val := ⟨d.property.ne_zero⟩
  exact dyadic_window (18480 * d.val) A (dvd_mul_of_dvd_left (by decide : 4 ∣ 18480) _)

example (M A : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ W : ℝ in atTop, ∀ k > 1, M ^ k ≤ W ^ A → ∀ U ∈ Set.Icc W (W ^ A),
      ∃ p, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧ Real.log p ∈ Set.Icc U (U + W) :=
  prime_window M A hM

example : RHInterchange.FixedPrimeBound := RHRedWeakPNT.fixedBound
example : _root_.RiemannHypothesis := RHRedWeakPNT.radialRH

end RHRedWeakPNT.Checks
