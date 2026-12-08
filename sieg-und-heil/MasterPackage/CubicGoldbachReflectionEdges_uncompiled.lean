import MasterPackage.CubicSieveLateFactorEdges_uncompiled

set_option autoImplicit false

open scoped BigOperators

namespace MasterPackage.CubicGoldbachReflectionEdges

open ExactSieveWindowEdges CubicSieveLateFactorEdges
open GoldbachSectorGPRib

/-!
SOURCE ONLY — UNCOMPILED.

A bounded semiprime-factor search uses only integer operations,
primality of the factors, and the interval (A,sqrt(v)].
The cube-root cutoff classifies all surviving nonprimes.

For Goldbach at N < (A+1)^3 let C be the early wheel count,
L the left-semiprime failure count, R the right-semiprime failure
count, and I their intersection count. Reflection p -> N-p gives
L=R. The exact ordered Goldbach count G satisfies

    G + 2 L = C + I.

Thus C+I>2L is the exact remaining signed arithmetic margin.
This is a finite identity, not a proof of its eventual positivity.
-/

/-- Explicitly bounded factor search; no unbounded existential test. -/
def lateSemiprimeFactors (A v : ℕ) : Finset ℕ :=
  (Finset.Icc (A+1) v.sqrt).filter
    (fun p => p.Prime ∧ p ∣ v ∧ (v/p).Prime)

theorem lateSemiprimeFactors_pos_to_notPrime
    (A v : ℕ) (h : 0 < (lateSemiprimeFactors A v).card) :
    ¬ v.Prime := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp h
  obtain ⟨_,hprime,hd,hq⟩ := Finset.mem_filter.mp hp
  have he : p * (v/p) = v := by
    rw [mul_comm]
    exact Nat.div_mul_cancel hd
  rw [← he]
  exact semiprime_not_prime p (v/p) hprime hq

theorem lateSemiprimeFactors_pos_of_cubic_survivor
    (A v : ℕ) (hpass : wheelPrimeCheck A v = true)
    (hCube : v < (A+1)^3) (hn : ¬ v.Prime) :
    0 < (lateSemiprimeFactors A v).card := by
  obtain ⟨p,q,hAp,hpq,hp,hq,hEq,_⟩ :=
    CUBIC_SURVIVOR_IS_SEMIPRIME A v hpass hCube hn
  have hps : p ≤ v.sqrt := by
    apply Nat.le_sqrt.mpr
    rw [hEq]
    exact Nat.mul_le_mul_left p hpq
  have hd : p ∣ v := ⟨q,hEq⟩
  have he : p * (v/p) = v := by
    rw [mul_comm]
    exact Nat.div_mul_cancel hd
  have hqEq : v/p = q :=
    Nat.eq_of_mul_eq_mul_left hp.pos (he.trans hEq)
  refine Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega,hps⟩,hp,hd,?_⟩⟩
  simpa [hqEq] using hq

theorem CUBIC_SURVIVOR_PRIME_IFF_NO_LATE_SEMIPRIME
    (A v : ℕ) (hpass : wheelPrimeCheck A v = true)
    (hCube : v < (A+1)^3) :
    v.Prime ↔ (lateSemiprimeFactors A v).card = 0 := by
  constructor
  · intro hp
    by_contra hn
    exact lateSemiprimeFactors_pos_to_notPrime A v
      (Nat.pos_of_ne_zero hn) hp
  · intro h
    by_contra hn
    have hc := lateSemiprimeFactors_pos_of_cubic_survivor A v hpass hCube hn
    omega

def earlyGoldbachPairs (A N : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter (fun p =>
    wheelPrimeCheck A p = true ∧ wheelPrimeCheck A (N-p) = true)

theorem mem_earlyGoldbachPairs (A N p : ℕ) :
    p ∈ earlyGoldbachPairs A N ↔
      p ≤ N ∧ wheelPrimeCheck A p = true ∧ wheelPrimeCheck A (N-p) = true := by
  simp [earlyGoldbachPairs, Nat.lt_succ_iff]

theorem goldbachEarly_reflection (A N p : ℕ)
    (hp : p ∈ earlyGoldbachPairs A N) :
    N-p ∈ earlyGoldbachPairs A N := by
  obtain ⟨hpN,hp1,hp2⟩ := (mem_earlyGoldbachPairs A N p).mp hp
  refine (mem_earlyGoldbachPairs A N (N-p)).mpr
    ⟨Nat.sub_le N p,hp2,?_⟩
  have he : N-(N-p) = p := by omega
  rwa [he]

def leftSemiprimeFaults (A N : ℕ) : Finset ℕ :=
  (earlyGoldbachPairs A N).filter
    (fun p => 0 < (lateSemiprimeFactors A p).card)

def rightSemiprimeFaults (A N : ℕ) : Finset ℕ :=
  (earlyGoldbachPairs A N).filter
    (fun p => 0 < (lateSemiprimeFactors A (N-p)).card)

theorem leftFault_reflects_to_right (A N p : ℕ)
    (hp : p ∈ leftSemiprimeFaults A N) :
    N-p ∈ rightSemiprimeFaults A N := by
  obtain ⟨he,hf⟩ := Finset.mem_filter.mp hp
  have hle := ((mem_earlyGoldbachPairs A N p).mp he).1
  refine Finset.mem_filter.mpr ⟨goldbachEarly_reflection A N p he,?_⟩
  have hEq : N-(N-p) = p := by omega
  simpa only [hEq] using hf

theorem rightFault_reflects_to_left (A N p : ℕ)
    (hp : p ∈ rightSemiprimeFaults A N) :
    N-p ∈ leftSemiprimeFaults A N := by
  obtain ⟨he,hf⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨goldbachEarly_reflection A N p he,hf⟩

theorem GOLD_BACH_REFLECTION_FAULT_COUNTS_EQ (A N : ℕ) :
    (leftSemiprimeFaults A N).card = (rightSemiprimeFaults A N).card := by
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn (fun p : ℕ => N-p)
    · intro p hp
      exact leftFault_reflects_to_right A N p hp
    · intro p hp q hq hEq
      have hpN := ((mem_earlyGoldbachPairs A N p).mp (Finset.mem_filter.mp hp).1).1
      have hqN := ((mem_earlyGoldbachPairs A N q).mp (Finset.mem_filter.mp hq).1).1
      change N-p = N-q at hEq
      omega
  · apply Finset.card_le_card_of_injOn (fun p : ℕ => N-p)
    · intro p hp
      exact rightFault_reflects_to_left A N p hp
    · intro p hp q hq hEq
      have hpN := ((mem_earlyGoldbachPairs A N p).mp (Finset.mem_filter.mp hp).1).1
      have hqN := ((mem_earlyGoldbachPairs A N q).mp (Finset.mem_filter.mp hq).1).1
      change N-p = N-q at hEq
      omega

theorem semiprimeFault_union_subset (A N : ℕ) :
    leftSemiprimeFaults A N ∪ rightSemiprimeFaults A N ⊆ earlyGoldbachPairs A N := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · exact (Finset.mem_filter.mp hp).1
  · exact (Finset.mem_filter.mp hp).1

theorem GOLDBACH_FINAL_EQ_CUBIC_SURVIVORS_MINUS_FAULTS
    (A N : ℕ) (hCube : N < (A+1)^3) :
    goldbachWheelPairs N =
      earlyGoldbachPairs A N \ (leftSemiprimeFaults A N ∪ rightSemiprimeFaults A N) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨hi,hpL,hpR⟩ := Finset.mem_filter.mp hp
    have hpN : p ≤ N := by have := Finset.mem_range.mp hi; omega
    have hL := (WHEEL_CHECK_IFF_PRIME N.sqrt p (Nat.sqrt_le_sqrt hpN)).mp hpL
    have hR := (WHEEL_CHECK_IFF_PRIME N.sqrt (N-p)
      (Nat.sqrt_le_sqrt (Nat.sub_le N p))).mp hpR
    refine Finset.mem_sdiff.mpr ⟨(mem_earlyGoldbachPairs A N p).mpr
      ⟨hpN,prime_passes_wheel A hL,prime_passes_wheel A hR⟩,?_⟩
    intro hbad
    rcases Finset.mem_union.mp hbad with hbad | hbad
    · exact lateSemiprimeFactors_pos_to_notPrime A p
        (Finset.mem_filter.mp hbad).2 hL
    · exact lateSemiprimeFactors_pos_to_notPrime A (N-p)
        (Finset.mem_filter.mp hbad).2 hR
  · intro hp
    obtain ⟨he,hnot⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpN,hpL,hpR⟩ := (mem_earlyGoldbachPairs A N p).mp he
    have hLzero : (lateSemiprimeFactors A p).card = 0 := by
      by_contra h
      exact hnot (Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨he,Nat.pos_of_ne_zero h⟩)))
    have hRzero : (lateSemiprimeFactors A (N-p)).card = 0 := by
      by_contra h
      exact hnot (Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨he,Nat.pos_of_ne_zero h⟩)))
    have hL := (CUBIC_SURVIVOR_PRIME_IFF_NO_LATE_SEMIPRIME A p hpL
      (hpN.trans_lt hCube)).mpr hLzero
    have hR := (CUBIC_SURVIVOR_PRIME_IFF_NO_LATE_SEMIPRIME A (N-p) hpR
      ((Nat.sub_le N p).trans_lt hCube)).mpr hRzero
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      prime_passes_wheel _ hL,prime_passes_wheel _ hR⟩

/-- Exact natural-number identity, including the intersection correction. -/
theorem GOLDBACH_CUBIC_REFLECTION_LEDGER
    (A N : ℕ) (hCube : N < (A+1)^3) :
    (goldbachWheelPairs N).card + 2 * (leftSemiprimeFaults A N).card =
      (earlyGoldbachPairs A N).card +
        (leftSemiprimeFaults A N ∩ rightSemiprimeFaults A N).card := by
  have hc := Finset.card_sdiff_add_card_eq_card
    (semiprimeFault_union_subset A N)
  rw [← GOLDBACH_FINAL_EQ_CUBIC_SURVIVORS_MINUS_FAULTS A N hCube] at hc
  have hi := Finset.card_union_add_card_inter
    (leftSemiprimeFaults A N) (rightSemiprimeFaults A N)
  have he := GOLD_BACH_REFLECTION_FAULT_COUNTS_EQ A N
  omega

theorem GOLDBACH_PAIR_IFF_CUBIC_REFLECTION_MARGIN
    (A N : ℕ) (hCube : N < (A+1)^3) :
    GoldbachConjecture.FiniteCore.HasPrimePair N ↔
      2 * (leftSemiprimeFaults A N).card <
        (earlyGoldbachPairs A N).card +
          (leftSemiprimeFaults A N ∩ rightSemiprimeFaults A N).card := by
  rw [← GOLDBACH_WHEEL_POS_IFF_PAIR N]
  have h := GOLDBACH_CUBIC_REFLECTION_LEDGER A N hCube
  omega

/-- A weaker sufficient test ignoring the nonnegative overlap correction. -/
theorem GOLDBACH_OF_CUBIC_HALF_SURVIVORS
    (A N : ℕ) (hCube : N < (A+1)^3)
    (h : 2 * (leftSemiprimeFaults A N).card < (earlyGoldbachPairs A N).card) :
    GoldbachConjecture.FiniteCore.HasPrimePair N := by
  apply (GOLDBACH_PAIR_IFF_CUBIC_REFLECTION_MARGIN A N hCube).mpr
  omega

end MasterPackage.CubicGoldbachReflectionEdges

#print axioms MasterPackage.CubicGoldbachReflectionEdges.CUBIC_SURVIVOR_PRIME_IFF_NO_LATE_SEMIPRIME
#print axioms MasterPackage.CubicGoldbachReflectionEdges.GOLD_BACH_REFLECTION_FAULT_COUNTS_EQ
#print axioms MasterPackage.CubicGoldbachReflectionEdges.GOLDBACH_CUBIC_REFLECTION_LEDGER
#print axioms MasterPackage.CubicGoldbachReflectionEdges.GOLDBACH_PAIR_IFF_CUBIC_REFLECTION_MARGIN
#print axioms MasterPackage.CubicGoldbachReflectionEdges.GOLDBACH_OF_CUBIC_HALF_SURVIVORS
