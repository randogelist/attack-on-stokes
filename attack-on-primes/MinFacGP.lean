import PrimeSeedAdmissibility
import Mathlib.Tactic

/-!
# Exact GP first-hit encoding of `Nat.minFac`

This module gives a finite arithmetic GP encoding before any dyadic shell,
shift-operator, nilpotency, resolvent, or analytic compression layer is added.

For an integer `N`, the real diagonal is `1` exactly at nontrivial divisors
of `N` and `0` elsewhere.  Its first nonzero coordinate is therefore
`Nat.minFac N` whenever `N ≠ 1`.

The encoding is exact and reversible.  It does not evaluate `Nat.minFac`,
does not reduce the cost of divisibility testing, and introduces no axiom.
The fixed record-seed specialization does not use `RECORD_SEED_IS_PRIME`.
-/

set_option autoImplicit false

namespace PrimeSeedAdmissibility
namespace MinFacGP

/-- A coordinate is active exactly when it is a nontrivial divisor of `N`. -/
def DivisorHit (N q : ℕ) : Prop :=
  2 ≤ q ∧ q ∣ N

/-- The arithmetic GP diagonal attached to the nontrivial-divisor predicate. -/
def gpDiagonal (N q : ℕ) : ℝ :=
  if DivisorHit N q then 1 else 0

/-- `q` is the first active coordinate of the GP diagonal. -/
def FirstHit (N q : ℕ) : Prop :=
  gpDiagonal N q = 1 ∧
    ∀ m < q, gpDiagonal N m = 0

@[simp] theorem gpDiagonal_eq_one_iff {N q : ℕ} :
    gpDiagonal N q = 1 ↔ DivisorHit N q := by
  simp [gpDiagonal]

@[simp] theorem gpDiagonal_eq_zero_iff {N q : ℕ} :
    gpDiagonal N q = 0 ↔ ¬ DivisorHit N q := by
  simp [gpDiagonal]

/-- The least factor is an active coordinate whenever it is prime. -/
theorem minFac_is_hit {N : ℕ} (hN : N ≠ 1) :
    DivisorHit N (Nat.minFac N) :=
  ⟨(Nat.minFac_prime hN).two_le, Nat.minFac_dvd N⟩

/-- Every active coordinate lies at or to the right of `Nat.minFac N`. -/
theorem minFac_le_of_hit {N q : ℕ} (hq : DivisorHit N q) :
    Nat.minFac N ≤ q :=
  Nat.minFac_le_of_dvd hq.1 hq.2

/-- The GP diagonal is active at `Nat.minFac N`. -/
theorem gpDiagonal_minFac_eq_one {N : ℕ} (hN : N ≠ 1) :
    gpDiagonal N (Nat.minFac N) = 1 :=
  gpDiagonal_eq_one_iff.mpr (minFac_is_hit hN)

/-- Every coordinate strictly before `Nat.minFac N` is zero. -/
theorem gpDiagonal_eq_zero_of_lt_minFac {N m : ℕ}
    (hm : m < Nat.minFac N) : gpDiagonal N m = 0 := by
  apply gpDiagonal_eq_zero_iff.mpr
  intro hhit
  exact (not_le_of_gt hm) (minFac_le_of_hit hhit)

/-- `Nat.minFac N` is the first nonzero coordinate of the divisor diagonal. -/
theorem minFac_gp_firstHit {N : ℕ} (hN : N ≠ 1) :
    FirstHit N (Nat.minFac N) := by
  refine ⟨gpDiagonal_minFac_eq_one hN, ?_⟩
  intro m hm
  exact gpDiagonal_eq_zero_of_lt_minFac hm

/-- Exact reversible GP encoding of `Nat.minFac`. -/
theorem MINFAC_EQ_IFF_GP_FIRST_HIT {N q : ℕ} (hN : N ≠ 1) :
    q = Nat.minFac N ↔ FirstHit N q := by
  constructor
  · rintro rfl
    exact minFac_gp_firstHit hN
  · rintro ⟨hqOne, hbefore⟩
    have hqHit : DivisorHit N q := gpDiagonal_eq_one_iff.mp hqOne
    have hmin_le : Nat.minFac N ≤ q := minFac_le_of_hit hqHit
    have hq_le : q ≤ Nat.minFac N := by
      by_contra hnot
      have hlt : Nat.minFac N < q := lt_of_not_ge hnot
      have hzero : gpDiagonal N (Nat.minFac N) = 0 := hbefore _ hlt
      have hone : gpDiagonal N (Nat.minFac N) = 1 :=
        gpDiagonal_minFac_eq_one hN
      have : (1 : ℝ) = 0 := hone.symm.trans hzero
      exact one_ne_zero this
    exact le_antisymm hq_le hmin_le

/-- Generic Mersenne specialization: `primeStep p` is the GP first hit. -/
theorem PRIME_STEP_EQ_IFF_GP_FIRST_HIT {p q : ℕ} (hp : 1 < p) :
    q = primeStep p ↔ FirstHit (mersenne p) q := by
  have hN : mersenne p ≠ 1 := ne_of_gt (one_lt_mersenne.mpr hp)
  simpa [primeStep] using
    (MINFAC_EQ_IFF_GP_FIRST_HIT (N := mersenne p) (q := q) hN)

private theorem recordSeed_one_lt : 1 < recordSeed :=
  lt_of_lt_of_le (by decide : 1 < 3) recordSeed_three_le

/-- The exact record successor is recovered as the unique GP first hit. -/
theorem RECORD_SUCCESSOR_EQ_IFF_GP_FIRST_HIT (q : ℕ) :
    q = recordSuccessor ↔ FirstHit (mersenne recordSeed) q := by
  simpa [recordSuccessor] using
    (PRIME_STEP_EQ_IFF_GP_FIRST_HIT
      (p := recordSeed) (q := q) recordSeed_one_lt)

/-- Fixed-seed first-hit endpoint, independent of seed primality. -/
theorem RECORD_SUCCESSOR_GP_FIRST_HIT :
    FirstHit (mersenne recordSeed) recordSuccessor :=
  (RECORD_SUCCESSOR_EQ_IFF_GP_FIRST_HIT recordSuccessor).mp rfl

/-- Explicit coefficient readout for the fixed selected factor. -/
theorem RECORD_SUCCESSOR_GP_READOUT :
    gpDiagonal (mersenne recordSeed) recordSuccessor = 1 ∧
      ∀ q < recordSuccessor, gpDiagonal (mersenne recordSeed) q = 0 :=
  RECORD_SUCCESSOR_GP_FIRST_HIT

end MinFacGP
end PrimeSeedAdmissibility
