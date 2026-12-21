import PrimeRootDecomposition
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace PrimeSeedAdmissibility

/-- Two is a square modulo every prime factor of a Mersenne number
whose exponent is an odd prime. -/
theorem prime_factor_two_isSquare
    {p q : ℕ} (hp : Nat.Prime p) (hp_three : 3 ≤ p)
    (hq : Nat.Prime q) (hdiv : q ∣ mersenne p) :
    IsSquare (2 : ZMod q) := by
  have horder : orderOf (2 : ZMod q) = p :=
    (prime_factor_order_and_pred_dvd hp hq hdiv).1
  have hpow : (2 : ZMod q) ^ p = 1 := by
    rw [← horder]
    exact pow_orderOf_eq_one (2 : ZMod q)
  obtain ⟨m, hm⟩ :=
    exists_pow_eq_pow_two_mul hpow (hp.odd_iff.mpr hp_three) 1
  refine ⟨(2 : ZMod q) ^ m, ?_⟩
  calc
    (2 : ZMod q) = (2 : ZMod q) ^ (2 * m) := by
      simpa only [pow_one] using hm
    _ = (2 : ZMod q) ^ m * (2 : ZMod q) ^ m := by
      rw [two_mul, pow_add]

/-- A nonsquare value of two rules out every odd-prime predecessor. -/
theorem isPrimeRoot_of_two_nonsquare
    {q : ℕ} (hq : Nat.Prime q) (hq_three : 3 ≤ q)
    (hnonsquare : ¬ IsSquare (2 : ZMod q)) : IsPrimeRoot q := by
  refine ⟨hq, hq_three, ?_⟩
  rintro ⟨p, hp, hp_three, hstep⟩
  have hdiv : q ∣ mersenne p := by
    rw [← hstep]
    exact primeStep_dvd p
  exact hnonsquare (prime_factor_two_isSquare hp hp_three hq hdiv)

/-- Every prime congruent to three or five modulo eight is a root. -/
theorem isPrimeRoot_of_mod_eight
    {q : ℕ} (hq : Nat.Prime q)
    (hmod : q % 8 = 3 ∨ q % 8 = 5) : IsPrimeRoot q := by
  have hq_three : 3 ≤ q := by omega
  letI : Fact q.Prime := ⟨hq⟩
  apply isPrimeRoot_of_two_nonsquare hq hq_three
  intro hsquare
  have hres :=
    (ZMod.exists_sq_eq_two_iff (p := q) (by omega : q ≠ 2)).mp hsquare
  omega

end PrimeSeedAdmissibility
