import PrimeSeedAdmissibility
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Set.Finite.Basic

/-!
# Unique decomposition of odd primes into Mersenne-factor chains

For `primeStep p = Nat.minFac (2 ^ p - 1)`, a root is an odd prime with
no predecessor among the odd primes. Every odd prime lies at a unique
finite depth on the chain of a unique root.

The proof uses the generic order and growth theorems from
`PrimeSeedAdmissibility`. It does not use `RECORD_SEED_IS_PRIME` and introduces
no new axioms. No infinitude claim about the set of roots is made here.

This file is prepared source. Native work-check results must be recorded
separately; preparation alone is not a compilation or certification claim.
-/

namespace PrimeSeedAdmissibility

/-- Odd primes represented by primality and the lower bound three. -/
def OddPrime := {p : ℕ // Nat.Prime p ∧ 3 ≤ p}

/-- A root has no predecessor under `primeStep` within the odd primes. -/
def IsPrimeRoot (q : ℕ) : Prop :=
  Nat.Prime q ∧ 3 ≤ q ∧
    ¬ ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ primeStep p = q

/-- A nonroot is an odd prime with an odd-prime predecessor. -/
def IsPrimeNonroot (q : ℕ) : Prop :=
  Nat.Prime q ∧ 3 ≤ q ∧
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ primeStep p = q

def PrimeRoot := {q : ℕ // IsPrimeRoot q}

theorem isPrimeRoot_iff_not_isPrimeNonroot
    {q : ℕ} (hq : Nat.Prime q) (hq_three : 3 ≤ q) :
    IsPrimeRoot q ↔ ¬ IsPrimeNonroot q := by
  constructor
  · intro hroot hnonroot
    exact hroot.2.2 hnonroot.2.2
  · intro hnot
    exact ⟨hq, hq_three, fun hpre => hnot ⟨hq, hq_three, hpre⟩⟩

theorem oddPrime_root_or_nonroot
    {q : ℕ} (hq : Nat.Prime q) (hq_three : 3 ≤ q) :
    IsPrimeRoot q ∨ IsPrimeNonroot q := by
  classical
  by_cases hpre : ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ primeStep p = q
  · exact Or.inr ⟨hq, hq_three, hpre⟩
  · exact Or.inl ⟨hq, hq_three, hpre⟩

/-- Equality of successors determines equality of the prime exponents. -/
theorem primeStep_injective_on_primes
    {p r : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (heq : primeStep p = primeStep r) : p = r := by
  have hp_order : orderOf (2 : ZMod (primeStep p)) = p :=
    (prime_factor_order_and_pred_dvd hp (primeStep_prime hp) (primeStep_dvd p)).1
  have hr_order : orderOf (2 : ZMod (primeStep r)) = r :=
    (prime_factor_order_and_pred_dvd hr (primeStep_prime hr) (primeStep_dvd r)).1
  rw [heq] at hp_order
  exact hp_order.symm.trans hr_order

/-- The recursively defined chain is precisely the iterate of `primeStep`. -/
theorem primeChain_eq_iterate (p n : ℕ) :
    primeChain p n = (primeStep^[n]) p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      primeChain p (n + 1) = primeStep (primeChain p n) := rfl
      _ = primeStep ((primeStep^[n]) p) := congrArg primeStep ih
      _ = (primeStep^[n + 1]) p :=
        (Function.iterate_succ_apply' primeStep n p).symm

/-- Repeated predecessor descent terminates because every predecessor is
strictly smaller than its successor. -/
theorem exists_prime_root_decomposition (q : ℕ) :
    Nat.Prime q → 3 ≤ q →
      ∃ r n : ℕ, IsPrimeRoot r ∧ primeChain r n = q := by
  classical
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq hq_three
    by_cases hpre : ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ primeStep p = q
    · obtain ⟨p, hp, hp_three, hpq⟩ := hpre
      have hp_lt : p < q := by
        rw [← hpq]
        exact primeStep_gt hp
      obtain ⟨r, n, hr, hchain⟩ := ih p hp_lt hp hp_three
      refine ⟨r, n + 1, hr, ?_⟩
      change primeStep (primeChain r n) = q
      rw [hchain, hpq]
    · exact ⟨q, 0, ⟨hq, hq_three, hpre⟩, rfl⟩

/-- Two chains starting at roots can coincide only at identical roots and
identical depths. Cancellation uses exact multiplicative order. -/
theorem prime_root_chain_unique
    {r s : ℕ} (hr : IsPrimeRoot r) (hs : IsPrimeRoot s) :
    ∀ m n : ℕ, primeChain r m = primeChain s n → r = s ∧ m = n := by
  intro m
  induction m with
  | zero =>
    intro n heq
    cases n with
    | zero => exact ⟨heq, rfl⟩
    | succ n =>
      exfalso
      apply hr.2.2
      have hinv := primeChain_invariant hs.1 hs.2.1 n
      refine ⟨primeChain s n, hinv.1, hinv.2, ?_⟩
      exact heq.symm
  | succ m ih =>
    intro n heq
    cases n with
    | zero =>
      exfalso
      apply hs.2.2
      have hinv := primeChain_invariant hr.1 hr.2.1 m
      refine ⟨primeChain r m, hinv.1, hinv.2, ?_⟩
      exact heq
    | succ n =>
      have hprev : primeChain r m = primeChain s n :=
        primeStep_injective_on_primes
          (primeChain_invariant hr.1 hr.2.1 m).1
          (primeChain_invariant hs.1 hs.2.1 n).1 heq
      have hu := ih n hprev
      exact ⟨hu.1, congrArg Nat.succ hu.2⟩

theorem prime_root_chain_eq_iff
    {r s : ℕ} (hr : IsPrimeRoot r) (hs : IsPrimeRoot s) (m n : ℕ) :
    primeChain r m = primeChain s n ↔ r = s ∧ m = n := by
  constructor
  · exact prime_root_chain_unique hr hs m n
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Natural-number formulation of the unique root and unique depth. -/
theorem prime_root_unique_decomposition
    (q : ℕ) (hq : Nat.Prime q) (hq_three : 3 ≤ q) :
    ∃! z : ℕ × ℕ, IsPrimeRoot z.1 ∧ primeChain z.1 z.2 = q := by
  obtain ⟨r, n, hr, hchain⟩ :=
    exists_prime_root_decomposition q hq hq_three
  refine ⟨(r, n), ⟨hr, hchain⟩, ?_⟩
  intro z hz
  have hu := prime_root_chain_unique hz.1 hr z.2 n (hz.2.trans hchain.symm)
  exact Prod.ext hu.1 hu.2

/-- Send a root and a depth to the corresponding odd prime. -/
def fromRootDepth (z : PrimeRoot × ℕ) : OddPrime :=
  ⟨primeChain z.1.val z.2,
    primeChain_invariant z.1.property.1 z.1.property.2.1 z.2⟩

@[simp]
theorem fromRootDepth_val (r : PrimeRoot) (n : ℕ) :
    (fromRootDepth (r, n)).val = primeChain r.val n := rfl

theorem fromRootDepth_injective : Function.Injective fromRootDepth := by
  intro x y heq
  rcases x with ⟨r, m⟩
  rcases y with ⟨s, n⟩
  have hval : primeChain r.val m = primeChain s.val n :=
    congrArg (fun q : OddPrime => q.val) heq
  have hu := prime_root_chain_unique r.property s.property m n hval
  exact Prod.ext (Subtype.ext hu.1) hu.2

theorem fromRootDepth_surjective : Function.Surjective fromRootDepth := by
  intro q
  obtain ⟨r, n, hr, hchain⟩ :=
    exists_prime_root_decomposition q.val q.property.1 q.property.2
  refine ⟨(⟨r, hr⟩, n), ?_⟩
  apply Subtype.ext
  exact hchain

/-- The root/depth parametrization is a bijection onto all odd primes. -/
theorem fromRootDepth_bijective : Function.Bijective fromRootDepth :=
  ⟨fromRootDepth_injective, fromRootDepth_surjective⟩

/-- Every odd prime has a unique root coordinate and depth coordinate. -/
noncomputable def primeRootEquiv : (PrimeRoot × ℕ) ≃ OddPrime :=
  Equiv.ofBijective fromRootDepth fromRootDepth_bijective

@[simp]
theorem primeRootEquiv_apply (z : PrimeRoot × ℕ) :
    primeRootEquiv z = fromRootDepth z := rfl

theorem primeRootChain_injective {r : ℕ} (hr : IsPrimeRoot r) :
    Function.Injective (primeChain r) := by
  intro m n heq
  exact (prime_root_chain_unique hr hr m n heq).2

/-- Every root generates infinitely many distinct primes. -/
theorem primeRootChain_infinite {r : ℕ} (hr : IsPrimeRoot r) :
    (Set.range (primeChain r)).Infinite :=
  Set.infinite_range_of_injective (primeRootChain_injective hr)

/-- Distinct roots generate disjoint chains. -/
theorem primeRootChains_disjoint
    {r s : ℕ} (hr : IsPrimeRoot r) (hs : IsPrimeRoot s) (hrs : r ≠ s) :
    Disjoint (Set.range (primeChain r)) (Set.range (primeChain s)) := by
  apply Set.disjoint_left.mpr
  intro q hqr hqs
  obtain ⟨m, hm⟩ := hqr
  obtain ⟨n, hn⟩ := hqs
  exact hrs (prime_root_chain_unique hr hs m n (hm.trans hn.symm)).1

/-- The domain of predecessors is the odd primes, so three is a root. -/
theorem three_isPrimeRoot : IsPrimeRoot 3 := by
  refine ⟨Nat.prime_three, le_rfl, ?_⟩
  rintro ⟨p, hp, hp_three, hstep⟩
  have hgt : p < primeStep p := primeStep_gt hp
  rw [hstep] at hgt
  omega

end PrimeSeedAdmissibility
