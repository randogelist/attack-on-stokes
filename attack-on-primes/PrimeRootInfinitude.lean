import PrimeRootDecomposition
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Exact predecessor test and infinitely many prime roots

An odd prime can have an odd-prime predecessor under `primeStep` only if
two is a square modulo that prime. In particular, primes congruent to
three or five modulo eight are roots.

A finite product argument, using the Jacobi symbol of two modulo
`4 * P - 1`, produces a root outside any finite set of roots. This proves
infinitude without a prime-counting theorem or a conjecture about
Mersenne primes. None of the endpoints uses `RECORD_SEED_IS_PRIME`.

This file is prepared source. Native work-check results must be recorded
separately; preparation alone is not a compilation or certification claim.
-/

namespace PrimeSeedAdmissibility

/-- Exact predecessor criterion. Prime order alone does not suffice: the
least-prime-factor equality is also required. -/
theorem isPrimeNonroot_iff_order
    {q : ℕ} (hq : Nat.Prime q) (hq_three : 3 ≤ q) :
    IsPrimeNonroot q ↔
      Nat.Prime (orderOf (2 : ZMod q)) ∧
      3 ≤ orderOf (2 : ZMod q) ∧
      primeStep (orderOf (2 : ZMod q)) = q := by
  constructor
  · intro hn
    obtain ⟨p, hp, hp_three, hstep⟩ := hn.2.2
    have hdiv : q ∣ mersenne p := by
      rw [← hstep]
      exact primeStep_dvd p
    have horder : orderOf (2 : ZMod q) = p :=
      (prime_factor_order_and_pred_dvd hp hq hdiv).1
    rw [horder]
    exact ⟨hp, hp_three, hstep⟩
  · rintro ⟨hp, hp_three, hstep⟩
    exact ⟨hq, hq_three, orderOf (2 : ZMod q), hp, hp_three, hstep⟩

theorem isPrimeRoot_iff_order
    {q : ℕ} (hq : Nat.Prime q) (hq_three : 3 ≤ q) :
    IsPrimeRoot q ↔
      ¬ (Nat.Prime (orderOf (2 : ZMod q)) ∧
        3 ≤ orderOf (2 : ZMod q) ∧
        primeStep (orderOf (2 : ZMod q)) = q) := by
  rw [isPrimeRoot_iff_not_isPrimeNonroot hq hq_three,
    isPrimeNonroot_iff_order hq hq_three]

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

private theorem prime_roots_prod_odd (s : Finset ℕ) :
    (∀ q ∈ s, IsPrimeRoot q) → Odd (s.prod fun q => q) := by
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa using (odd_one : Odd (1 : ℕ))
  | @insert a s ha ih =>
    intro hs
    rw [Finset.prod_insert ha]
    have haroot := hs a (Finset.mem_insert_self a s)
    have hsroot : ∀ q ∈ s, IsPrimeRoot q :=
      fun q hq => hs q (Finset.mem_insert_of_mem hq)
    exact (haroot.1.odd_iff.mpr haroot.2.1).mul (ih hsroot)

/-- The finite-product construction always finds another root. -/
theorem exists_primeRoot_not_mem
    (s : Finset ℕ) (hs : ∀ q ∈ s, IsPrimeRoot q) :
    ∃ q : ℕ, IsPrimeRoot q ∧ q ∉ s := by
  let P : ℕ := s.prod fun q => q
  let N : ℕ := 4 * P - 1
  have hPodd : Odd P := prime_roots_prod_odd s hs
  have hPmod : P % 2 = 1 := Nat.odd_iff.mp hPodd
  have hNmod : N % 8 = 3 := by
    dsimp [N]
    omega
  have hNmod_two : N % 2 = 1 := by omega
  have hNodd : Odd N := Nat.odd_iff.mpr hNmod_two
  have hJ : jacobiSym (2 : ℤ) N = -1 := by
    rw [jacobiSym.at_two hNodd, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hNmod_two, hNmod]
  obtain ⟨q, hq, hqN, hqJ⟩ :=
    jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
  have hq_ne_two : q ≠ 2 := hNodd.ne_two_of_dvd_nat hqN
  have hq_three : 3 ≤ q := hq.odd_iff.mp (hq.odd_of_ne_two hq_ne_two)
  have hnonsquare : ¬ IsSquare (2 : ZMod q) := by
    simpa only [Int.cast_ofNat] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hqJ
  refine ⟨q, isPrimeRoot_of_two_nonsquare hq hq_three hnonsquare, ?_⟩
  intro hqin
  have hqP : q ∣ P := Finset.dvd_prod_of_mem (fun p : ℕ => p) hqin
  have hq_fourP : q ∣ 4 * P := dvd_mul_of_dvd_right hqP 4
  have hdifference : 4 * P - N = 1 := by
    dsimp [N]
    omega
  have hq_one : q ∣ 1 := by
    have hd := Nat.dvd_sub hq_fourP hqN
    rwa [hdifference] at hd
  exact hq.not_dvd_one hq_one

/-- There are infinitely many roots, not merely infinitely many points
on the chain of any one root. -/
theorem primeRoots_infinite : {q : ℕ | IsPrimeRoot q}.Infinite := by
  classical
  intro hfinite
  have hs : ∀ q ∈ hfinite.toFinset, IsPrimeRoot q := by
    intro q hq
    exact hfinite.mem_toFinset.mp hq
  obtain ⟨q, hqroot, hqnot⟩ := exists_primeRoot_not_mem hfinite.toFinset hs
  exact hqnot (hfinite.mem_toFinset.mpr hqroot)

/-- Roots occur beyond every prescribed natural-number bound. -/
theorem exists_primeRoot_gt (B : ℕ) :
    ∃ q : ℕ, B < q ∧ IsPrimeRoot q := by
  classical
  let s : Finset ℕ := (Finset.range (B + 1)).filter IsPrimeRoot
  have hs : ∀ q ∈ s, IsPrimeRoot q := by
    intro q hq
    exact (Finset.mem_filter.mp hq).2
  obtain ⟨q, hqroot, hqnot⟩ := exists_primeRoot_not_mem s hs
  refine ⟨q, ?_, hqroot⟩
  by_contra hle
  apply hqnot
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqroot⟩

end PrimeSeedAdmissibility
