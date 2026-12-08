import MasterPackage.ExactSieveWindowEdges_uncompiled

set_option autoImplicit false

open scoped BigOperators

namespace MasterPackage.SieveLedgerEdges

open ChallengerDefinitions ArithmeticSpecialisations
open ExactSieveWindowEdges GoldbachSectorGPRib

/-!
SOURCE ONLY — UNCOMPILED.

Strengthen the bounded-wheel test to every intermediate cutoff, not just
the final square-root cutoff. A candidate survives exactly when it is
at least two and has no proper prime divisor through that cutoff.

Successive prime steps now give a disjoint first-removal ledger: the
count at a final cutoff plus the sum of step removals equals the initial
count. In contrast to a sum of all incidence counts on one fixed wheel,
this ledger never double-counts a composite start.

The final selected deficit is an integer. It simultaneously checks finite
Goldbach prefix validity and requested counts for selected affine systems.
No target slope or real analytic data is used. It is an exact finite
criterion, not a cheap decision procedure for the infinite conjectures.
-/

theorem WHEEL_CHECK_IFF_NO_SMALL_PROPER_PRIME (B v : ℕ) :
    wheelPrimeCheck B v = true ↔
      2 ≤ v ∧ ∀ p : ℕ, p.Prime → p ≤ B → p ∣ v → p < v → False := by
  constructor
  · intro h
    by_cases hsmall : v ≤ B
    · have hp : v.Prime := Nat.prime_def_minFac.mpr
        (by simpa [wheelPrimeCheck, hsmall] using h)
      exact ⟨hp.two_le, fun p hpp _ hd hlt =>
        (Nat.prime_def_lt'.mp hp).2 p hpp.two_le hlt hd⟩
    · have hc : 2 ≤ v ∧ Nat.Coprime v B.factorial := by
        simpa [wheelPrimeCheck, hsmall] using h
      refine ⟨hc.1, ?_⟩
      intro p hp hle hd _hlt
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, hp, hd, hp.dvd_factorial.mpr hle⟩) hc.2
  · rintro ⟨hv, hproper⟩
    by_cases hsmall : v ≤ B
    · have hp : v.Prime := by
        by_contra hn
        have hmin : v.minFac < v := (Nat.not_prime_iff_minFac_lt hv).mp hn
        exact hproper v.minFac (Nat.minFac_prime (by omega))
          (hmin.le.trans hsmall) (Nat.minFac_dvd v) hmin
      exact prime_passes_wheel B hp
    · have hc : Nat.Coprime v B.factorial := by
        by_contra hn
        obtain ⟨p, hp, hd, hf⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
        have hle := hp.dvd_factorial.mp hf
        exact hproper p hp hle hd (lt_of_le_of_lt hle (lt_of_not_ge hsmall))
      simp [wheelPrimeCheck, hsmall, hv, hc]

theorem wheelCheck_of_larger_cutoff {A B v : ℕ} (hAB : A ≤ B)
    (h : wheelPrimeCheck B v = true) : wheelPrimeCheck A v = true := by
  obtain ⟨hv, hh⟩ := (WHEEL_CHECK_IFF_NO_SMALL_PROPER_PRIME B v).mp h
  exact (WHEEL_CHECK_IFF_NO_SMALL_PROPER_PRIME A v).mpr
    ⟨hv, fun p hp hle => hh p hp (hle.trans hAB)⟩

theorem sievedStarts_subset_of_cutoff
    (S : FiniteAffineSystem) {A B : ℕ} (hAB : A ≤ B) (R X : ℕ) :
    sievedStarts S B R X ⊆ sievedStarts S A R X := by
  intro n hn
  obtain ⟨hi, h⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hi, (affineWheelCheck_iff S A n).mpr
    (fun L hL => wheelCheck_of_larger_cutoff hAB
      ((affineWheelCheck_iff S B n).mp h L hL))⟩

theorem sieveCount_antitone (S : FiniteAffineSystem) (R X : ℕ) :
    Antitone (fun B => sieveCount S B R X) := by
  intro A B hAB
  exact Finset.card_le_card (sievedStarts_subset_of_cutoff S hAB R X)

/-- Exact interval-of-primes removal, at ANY larger cutoff. -/
theorem SIEVE_EQ_EARLIER_MINUS_LATE_UNION
    (S : FiniteAffineSystem) (A B R X : ℕ) (hAB : A ≤ B) :
    sievedStarts S B R X =
      sievedStarts S A R X \ lateRemovalSet S A B R X := by
  classical
  ext n
  constructor
  · intro hn
    have hpartial := sievedStarts_subset_of_cutoff S hAB R X hn
    obtain ⟨_, hpass⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_sdiff.mpr ⟨hpartial, ?_⟩
    intro hbad
    obtain ⟨p, hp, hnp⟩ := Finset.mem_biUnion.mp hbad
    obtain ⟨hpI, hpprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, L, hL, hd, hlt⟩ :=
      (mem_properDivisorStarts_iff S A R X p n).mp hnp
    have hLpass := (affineWheelCheck_iff S B n).mp hpass L hL
    exact ((WHEEL_CHECK_IFF_NO_SMALL_PROPER_PRIME B (L.eval n)).mp hLpass).2
      p hpprime (Finset.mem_Icc.mp hpI).2 hd hlt
  · intro hn
    obtain ⟨hpartial, hnot⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hi, hpass⟩ := Finset.mem_filter.mp hpartial
    refine Finset.mem_filter.mpr ⟨hi, (affineWheelCheck_iff S B n).mpr ?_⟩
    intro L hL
    obtain ⟨hL2, hLpass⟩ :=
      (WHEEL_CHECK_IFF_NO_SMALL_PROPER_PRIME A (L.eval n)).mp
        ((affineWheelCheck_iff S A n).mp hpass L hL)
    refine (WHEEL_CHECK_IFF_NO_SMALL_PROPER_PRIME B (L.eval n)).mpr
      ⟨hL2, ?_⟩
    intro p hp hle hd hlt
    by_cases hsmall : p ≤ A
    · exact hLpass p hp hsmall hd hlt
    · apply hnot
      apply Finset.mem_biUnion.mpr
      refine ⟨p, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hp⟩, ?_⟩
      exact (mem_properDivisorStarts_iff S A R X p n).mpr
        ⟨hpartial, L, hL, hd, hlt⟩

def stepRemoval (S : FiniteAffineSystem) (A R X : ℕ) : Finset ℕ :=
  if (A+1).Prime then properDivisorStarts S A R X (A+1) else ∅

theorem stepRemoval_eq_lateUnion (S : FiniteAffineSystem) (A R X : ℕ) :
    stepRemoval S A R X = lateRemovalSet S A (A+1) R X := by
  classical
  by_cases hp : (A+1).Prime
  · simp [stepRemoval, lateRemovalSet, latePrimes, hp]
  · simp [stepRemoval, lateRemovalSet, latePrimes, hp]

theorem SIEVE_SUCCESSOR_REMOVE (S : FiniteAffineSystem) (A R X : ℕ) :
    sievedStarts S (A+1) R X =
      sievedStarts S A R X \ stepRemoval S A R X := by
  rw [stepRemoval_eq_lateUnion]
  exact SIEVE_EQ_EARLIER_MINUS_LATE_UNION S A (A+1) R X (Nat.le_succ A)

theorem stepRemoval_subset (S : FiniteAffineSystem) (A R X : ℕ) :
    stepRemoval S A R X ⊆ sievedStarts S A R X := by
  rw [stepRemoval_eq_lateUnion]
  exact lateRemoval_subset S A (A+1) R X

/-- Each composite start is charged only when first removed. -/
theorem SIEVE_STEP_COUNT_CONSERVATION (S : FiniteAffineSystem) (A R X : ℕ) :
    sieveCount S (A+1) R X + (stepRemoval S A R X).card =
      sieveCount S A R X := by
  unfold sieveCount
  rw [SIEVE_SUCCESSOR_REMOVE]
  exact Finset.card_sdiff_add_card_eq_card (stepRemoval_subset S A R X)

theorem SIEVE_LEDGER_CONSERVATION (S : FiniteAffineSystem) (B R X : ℕ) :
    sieveCount S B R X +
      (∑ A ∈ Finset.range B, (stepRemoval S A R X).card) =
      sieveCount S 0 R X := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ]
    have hs := SIEVE_STEP_COUNT_CONSERVATION S B R X
    omega

theorem FINAL_SIEVE_LEDGER (S : FiniteAffineSystem) (R X : ℕ) :
    affineTailPrimePatternCount S R X +
      (∑ A ∈ Finset.range (finalCutoff S X), (stepRemoval S A R X).card) =
      sieveCount S 0 R X := by
  rw [← FINAL_SIEVE_COUNT_EQ_LITERAL_AFFINE_COUNT]
  exact SIEVE_LEDGER_CONSERVATION S (finalCutoff S X) R X

/-- One integer for arbitrary finite selected count requirements and a
Goldbach prefix. No arbitrary slope, Mangoldt weight or infinite sum. -/
def selectedIntegerDeficit
    (S : ℕ → FiniteAffineSystem) (quota : ℕ → ℕ) (R X K : ℕ) : ℕ :=
  goldbachWheelFailures X +
    ∑ j ∈ Finset.range K,
      (quota j - sieveCount (S j) (finalCutoff (S j) X) R X)

theorem SELECTED_INTEGER_DEFICIT_ZERO_IFF
    (S : ℕ → FiniteAffineSystem) (quota : ℕ → ℕ) (R X K : ℕ) :
    selectedIntegerDeficit S quota R X K = 0 ↔
      GoldbachValidUpTo X ∧
        ∀ j < K, quota j ≤ affineTailPrimePatternCount (S j) R X := by
  unfold selectedIntegerDeficit
  simp only [FINAL_SIEVE_COUNT_EQ_LITERAL_AFFINE_COUNT]
  constructor
  · intro h
    have hg : goldbachWheelFailures X = 0 := by omega
    refine ⟨(GOLDBACH_WHEEL_FAILURES_ZERO_IFF_PREFIX X).mp hg, ?_⟩
    intro j hj
    have hterm : quota j - affineTailPrimePatternCount (S j) R X ≤
        ∑ i ∈ Finset.range K,
          (quota i - affineTailPrimePatternCount (S i) R X) :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hj)
    omega
  · rintro ⟨hg, hq⟩
    have hz := (GOLDBACH_WHEEL_FAILURES_ZERO_IFF_PREFIX X).mpr hg
    rw [hz, zero_add]
    apply Finset.sum_eq_zero
    intro j hj
    exact Nat.sub_eq_zero_of_le (hq j (Finset.mem_range.mp hj))

theorem ZERO_INTEGER_DEFICIT_TO_GOLDBACH_AND_WINDOWS
    (S : ℕ → FiniteAffineSystem) (R X K : ℕ)
    (h : selectedIntegerDeficit S (fun _ => 1) R X K = 0) :
    (∀ N : ℕ, N ≤ X → 4 ≤ N → 2 ∣ N →
      GoldbachConjecture.FiniteCore.HasPrimePair N) ∧
    ∀ j < K, ∃ n : ℕ, R ≤ n ∧ n ≤ X ∧ (S j).PrimePatternAt n := by
  obtain ⟨hg, hq⟩ := (SELECTED_INTEGER_DEFICIT_ZERO_IFF S
    (fun _ => 1) R X K).mp h
  refine ⟨fun N hNX h4 he =>
    GoldbachConjecture.FiniteCore.pair_of_weightedCount_pos (hg N hNX h4 he), ?_⟩
  intro j hj
  apply (FINAL_SIEVE_POS_IFF_WINDOW_HIT (S j) R X).mp
  rw [FINAL_SIEVE_COUNT_EQ_LITERAL_AFFINE_COUNT]
  have hc := hq j hj
  omega

end MasterPackage.SieveLedgerEdges

#print axioms MasterPackage.SieveLedgerEdges.WHEEL_CHECK_IFF_NO_SMALL_PROPER_PRIME
#print axioms MasterPackage.SieveLedgerEdges.SIEVE_EQ_EARLIER_MINUS_LATE_UNION
#print axioms MasterPackage.SieveLedgerEdges.SIEVE_LEDGER_CONSERVATION
#print axioms MasterPackage.SieveLedgerEdges.FINAL_SIEVE_LEDGER
#print axioms MasterPackage.SieveLedgerEdges.SELECTED_INTEGER_DEFICIT_ZERO_IFF
#print axioms MasterPackage.SieveLedgerEdges.ZERO_INTEGER_DEFICIT_TO_GOLDBACH_AND_WINDOWS
