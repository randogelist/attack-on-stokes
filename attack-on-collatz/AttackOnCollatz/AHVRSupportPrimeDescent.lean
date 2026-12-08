import AttackOnCollatz.AHVRSupportSharpCapstone

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Constructive prime-support front door for Collatz

This module isolates four prime-only formulations:

* every prime start has actual orbit minimum one;
* every prime above two has a smaller prime with the same orbit minimum;
* every prime above two has an actual forward-orbit checkpoint at a smaller
  prime;
* every prime above two merely coalesces with a smaller prime.

The four formulations are proved equivalent without any analytic input.  The
published Mazur density gap and the existing AHVRPNT total-variation receiver
then identify them with the full ordinary Collatz statement.
-/

/-- Every prime start belongs to the good orbit-minimum basin. -/
def PrimeSupportCollatz : Prop :=
  ∀ p : ℕ, Nat.Prime p → orbitMinimum p = 1

/-- Every prime above two has a strictly smaller prime carrying the same actual
orbit minimum. -/
def PrimeMinimumDescent : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧
      orbitMinimum p = orbitMinimum q

/-- Every prime above two encounters a strictly smaller prime on its forward
shortcut orbit. -/
def PrimeCheckpointDescent : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧
      ∃ t : ℕ, iterate t p = q

/-- Every prime above two coalesces with a strictly smaller prime.  This is the
weakest constructive descent interface: the two orbits may meet at different
times, and no direct hit is required. -/
def PrimeCoalescenceDescent : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧
      ∃ r s : ℕ, iterate r p = iterate s q

/-- The prime base point `2` has orbit minimum one. -/
theorem orbitMinimum_two_eq_one : orbitMinimum 2 = 1 := by
  apply (orbitMinimum_eq_one_iff_reaches_one (by norm_num : 0 < (2 : ℕ))).2
  refine ⟨1, ?_⟩
  norm_num [iterate, step]

/-- The two-cycle `{1,2}` is closed under every finite shortcut iterate. -/
theorem iterate_mem_one_two (t n : ℕ) (hn : n = 1 ∨ n = 2) :
    iterate t n = 1 ∨ iterate t n = 2 := by
  induction t generalizing n with
  | zero => simpa [iterate] using hn
  | succ t ih =>
      change iterate t (step n) = 1 ∨ iterate t (step n) = 2
      apply ih (step n)
      rcases hn with rfl | rfl
      · right
        norm_num [step]
      · left
        norm_num [step]

/-- Once an orbit reaches one, every later tail still reaches one. -/
theorem iterate_tail_reaches_one
    {n : ℕ} (hReach : ∃ k : ℕ, iterate k n = 1) (s : ℕ) :
    ∃ k : ℕ, iterate k (iterate s n) = 1 := by
  obtain ⟨r, hr⟩ := hReach
  by_cases hsr : s ≤ r
  · refine ⟨r - s, ?_⟩
    rw [← iterate_add]
    have hsum : s + (r - s) = r := Nat.add_sub_of_le hsr
    rw [hsum, hr]
  · have hrs : r ≤ s := by omega
    have hsum : r + (s - r) = s := Nat.add_sub_of_le hrs
    have htail : iterate s n = iterate (s - r) 1 := by
      calc
        iterate s n = iterate (r + (s - r)) n := by rw [hsum]
        _ = iterate (s - r) (iterate r n) := iterate_add r (s - r) n
        _ = iterate (s - r) 1 := by rw [hr]
    rw [htail]
    rcases iterate_mem_one_two (s - r) 1 (Or.inl rfl) with hOne | hTwo
    · refine ⟨0, ?_⟩
      simpa [iterate, hOne]
    · refine ⟨1, ?_⟩
      norm_num [iterate, step, hTwo]

/-- Minimum descent closes every prime start by strong induction. -/
theorem primeSupportCollatz_of_minimumDescent
    (hDescent : PrimeMinimumDescent) :
    PrimeSupportCollatz := by
  have aux : ∀ p : ℕ, Nat.Prime p → orbitMinimum p = 1 := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
        intro hp
        by_cases hp2 : p = 2
        · simpa [hp2] using orbitMinimum_two_eq_one
        · have hpgt : 2 < p := by
            have hpge := hp.two_le
            omega
          obtain ⟨q, hqPrime, hqp, hMinimum⟩ :=
            hDescent p hp hpgt
          calc
            orbitMinimum p = orbitMinimum q := hMinimum
            _ = 1 := ih q hqp hqPrime
  exact aux

/-- If all prime starts are good, the fixed smaller prime `2` supplies minimum
descent. -/
theorem minimumDescent_of_primeSupportCollatz
    (hPrime : PrimeSupportCollatz) :
    PrimeMinimumDescent := by
  intro p hp hpgt
  refine ⟨2, Nat.prime_two, hpgt, ?_⟩
  rw [hPrime p hp, hPrime 2 Nat.prime_two]

/-- Prime support is exactly strict prime-minimum descent. -/
theorem primeSupportCollatz_iff_minimumDescent :
    PrimeSupportCollatz ↔ PrimeMinimumDescent :=
  ⟨minimumDescent_of_primeSupportCollatz,
    primeSupportCollatz_of_minimumDescent⟩

/-- Actual smaller-prime checkpoints close every prime start by strong
induction. -/
theorem primeSupportCollatz_of_checkpointDescent
    (hDescent : PrimeCheckpointDescent) :
    PrimeSupportCollatz := by
  have aux : ∀ p : ℕ, Nat.Prime p →
      ∃ k : ℕ, iterate k p = 1 := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
        intro hp
        by_cases hp2 : p = 2
        · subst p
          refine ⟨1, ?_⟩
          norm_num [iterate, step]
        · have hpgt : 2 < p := by
            have hpge := hp.two_le
            omega
          obtain ⟨q, hqPrime, hqp, t, ht⟩ :=
            hDescent p hp hpgt
          obtain ⟨k, hk⟩ := ih q hqp hqPrime
          refine ⟨t + k, ?_⟩
          rw [iterate_add, ht, hk]
  intro p hp
  have hpPos : 0 < p := by
    have hpge := hp.two_le
    omega
  exact (orbitMinimum_eq_one_iff_reaches_one hpPos).2 (aux p hp)

/-- If every prime start is good, its orbit reaches one and then reaches the
smaller prime `2` one shortcut step later. -/
theorem checkpointDescent_of_primeSupportCollatz
    (hPrime : PrimeSupportCollatz) :
    PrimeCheckpointDescent := by
  intro p hp hpgt
  have hpPos : 0 < p := by omega
  obtain ⟨k, hk⟩ :=
    (orbitMinimum_eq_one_iff_reaches_one hpPos).1 (hPrime p hp)
  refine ⟨2, Nat.prime_two, hpgt, k + 1, ?_⟩
  rw [iterate_add, hk]
  norm_num [iterate, step]

/-- Prime support is also exactly actual smaller-prime checkpoint descent. -/
theorem primeSupportCollatz_iff_checkpointDescent :
    PrimeSupportCollatz ↔ PrimeCheckpointDescent :=
  ⟨checkpointDescent_of_primeSupportCollatz,
    primeSupportCollatz_of_checkpointDescent⟩

/-- Strict prime coalescence closes all prime starts by well-founded induction. -/
theorem primeSupportCollatz_of_coalescenceDescent
    (hDescent : PrimeCoalescenceDescent) :
    PrimeSupportCollatz := by
  have aux : ∀ p : ℕ, Nat.Prime p → orbitMinimum p = 1 := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
        intro hp
        by_cases hp2 : p = 2
        · simpa [hp2] using orbitMinimum_two_eq_one
        · have hpgt : 2 < p := by
            have hpge := hp.two_le
            omega
          obtain ⟨q, hqPrime, hqp, r, s, hMeet⟩ :=
            hDescent p hp hpgt
          have hqPos : 0 < q := by
            have hqge := hqPrime.two_le
            omega
          have hqReach : ∃ k : ℕ, iterate k q = 1 :=
            (orbitMinimum_eq_one_iff_reaches_one hqPos).1
              (ih q hqp hqPrime)
          obtain ⟨k, hk⟩ := iterate_tail_reaches_one hqReach s
          have hpPos : 0 < p := by
            have hpge := hp.two_le
            omega
          apply (orbitMinimum_eq_one_iff_reaches_one hpPos).2
          refine ⟨r + k, ?_⟩
          rw [iterate_add, hMeet]
          exact hk
  exact aux

/-- Prime support itself supplies coalescence with the smaller prime `2` at the
common state `1`. -/
theorem coalescenceDescent_of_primeSupportCollatz
    (hPrime : PrimeSupportCollatz) :
    PrimeCoalescenceDescent := by
  intro p hp hpgt
  have hpPos : 0 < p := by omega
  obtain ⟨r, hr⟩ :=
    (orbitMinimum_eq_one_iff_reaches_one hpPos).1 (hPrime p hp)
  refine ⟨2, Nat.prime_two, hpgt, r, 1, ?_⟩
  rw [hr]
  norm_num [iterate, step]

/-- Prime support is exactly strict coalescence descent through primes. -/
theorem primeSupportCollatz_iff_coalescenceDescent :
    PrimeSupportCollatz ↔ PrimeCoalescenceDescent :=
  ⟨coalescenceDescent_of_primeSupportCollatz,
    primeSupportCollatz_of_coalescenceDescent⟩

/-- The constructive descent formulations are pairwise equivalent. -/
theorem primeMinimumDescent_iff_checkpointDescent :
    PrimeMinimumDescent ↔ PrimeCheckpointDescent :=
  primeSupportCollatz_iff_minimumDescent.symm.trans
    primeSupportCollatz_iff_checkpointDescent

theorem primeMinimumDescent_iff_coalescenceDescent :
    PrimeMinimumDescent ↔ PrimeCoalescenceDescent :=
  primeSupportCollatz_iff_minimumDescent.symm.trans
    primeSupportCollatz_iff_coalescenceDescent

theorem primeCheckpointDescent_iff_coalescenceDescent :
    PrimeCheckpointDescent ↔ PrimeCoalescenceDescent :=
  primeSupportCollatz_iff_checkpointDescent.symm.trans
    primeSupportCollatz_iff_coalescenceDescent

/-- Prime support makes the bad-prime mass identically zero at every cutoff. -/
theorem primeBadSupportCofinalZero_of_primeSupportCollatz
    (hPrime : PrimeSupportCollatz) :
    PrimeBadSupportCofinalZero := by
  intro ε hε X₀
  refine ⟨X₀, le_rfl, ?_⟩
  have hsum :
      (∑ p ∈ primesUpTo X₀,
        badMinimumIndicator (orbitMinimum p)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hpPrime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    simp [badMinimumIndicator, hPrime p hpPrime]
  have hzero : primeBadMass X₀ = 0 := by
    unfold primeBadMass primeMean
    rw [hsum]
    simp
  rw [hzero]
  exact hε.le

/-- Mazur's bad-density gap and total variation promote prime-only Collatz to
full orbit-minimum Collatz. -/
theorem orbitMinimumCollatz_of_primeSupportCollatz
    (hMazur : MazurBadDensityGap)
    (hTV : TotalVariationBound)
    (hPrime : PrimeSupportCollatz) :
    OrbitMinimumCollatz :=
  orbitMinimumCollatz_of_prime_bad_support hMazur
    native_collatzRateAbsorption hTV
    (primeBadSupportCofinalZero_of_primeSupportCollatz hPrime)

/-- Under Mazur and total variation, full Collatz is equivalent to convergence
of prime starts alone. -/
theorem orbitMinimumCollatz_iff_primeSupportCollatz
    (hMazur : MazurBadDensityGap)
    (hTV : TotalVariationBound) :
    OrbitMinimumCollatz ↔ PrimeSupportCollatz := by
  constructor
  · intro hCollatz p hp
    have hpPos : 0 < p := by
      have hpge := hp.two_le
      omega
    exact hCollatz p hpPos
  · exact orbitMinimumCollatz_of_primeSupportCollatz hMazur hTV

/-- Literature-aligned AHVRPNT equivalence: ordinary Collatz is equivalent to
prime-only Collatz. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_SUPPORT
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔ PrimeSupportCollatz := by
  rw [publishedOrdinaryCollatz_iff_orbitMinimumCollatz]
  exact orbitMinimumCollatz_iff_primeSupportCollatz
    (mazurBadDensityGap_of_publishedOrdinary hMazur)
    (AHVRPNT_COLLATZ_TOTAL_VARIATION_one_input hVariance)

/-- Ordinary Collatz is equivalently strict minimum descent through primes. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_MINIMUM_DESCENT
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔ PrimeMinimumDescent :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_SUPPORT
    hMazur hVariance).trans primeSupportCollatz_iff_minimumDescent

/-- Ordinary Collatz is equivalently actual smaller-prime orbit checkpoints. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_CHECKPOINT_DESCENT
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔ PrimeCheckpointDescent :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_SUPPORT
    hMazur hVariance).trans primeSupportCollatz_iff_checkpointDescent

/-- Ordinary Collatz is equivalently strict prime coalescence descent. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_COALESCENCE_DESCENT
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔ PrimeCoalescenceDescent :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_SUPPORT
    hMazur hVariance).trans primeSupportCollatz_iff_coalescenceDescent

/-- Direct closure from strict minimum descent. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_PRIME_MINIMUM_DESCENT
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (hDescent : PrimeMinimumDescent) :
    PublishedOrdinaryCollatz :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_MINIMUM_DESCENT
    hMazur hVariance).2 hDescent

/-- Direct closure from actual smaller-prime orbit checkpoints. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_PRIME_CHECKPOINT_DESCENT
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (hDescent : PrimeCheckpointDescent) :
    PublishedOrdinaryCollatz :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_CHECKPOINT_DESCENT
    hMazur hVariance).2 hDescent

/-- Direct closure from strict prime coalescence descent. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_OF_PRIME_COALESCENCE_DESCENT
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (hDescent : PrimeCoalescenceDescent) :
    PublishedOrdinaryCollatz :=
  (AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_COALESCENCE_DESCENT
    hMazur hVariance).2 hDescent

/-- Principal-sharp form of the prime-support equivalence. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_SUPPORT
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity) :
    PublishedOrdinaryCollatz ↔ PrimeSupportCollatz :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_SUPPORT hMazur
    (AHVRPNT_FIXED_WINDOW_VARIANCE_of_blocks hSharp hBlocks)

/-- Principal-sharp minimum-descent equivalence. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_MINIMUM_DESCENT
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity) :
    PublishedOrdinaryCollatz ↔ PrimeMinimumDescent :=
  (AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_SUPPORT
    hSharp hBlocks hMazur).trans primeSupportCollatz_iff_minimumDescent

/-- Principal-sharp checkpoint-descent equivalence. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_CHECKPOINT_DESCENT
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity) :
    PublishedOrdinaryCollatz ↔ PrimeCheckpointDescent :=
  (AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_SUPPORT
    hSharp hBlocks hMazur).trans primeSupportCollatz_iff_checkpointDescent

/-- Principal-sharp coalescence-descent equivalence. -/
theorem AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_COALESCENCE_DESCENT
    (hSharp : SharpPrincipal.PrincipalSharp)
    (hBlocks : RHToContinuousDyadicVariance)
    (hMazur : MazurPublishedOrdinaryDensity) :
    PublishedOrdinaryCollatz ↔ PrimeCoalescenceDescent :=
  (AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_IFF_PRIME_SUPPORT
    hSharp hBlocks hMazur).trans primeSupportCollatz_iff_coalescenceDescent

end AttackOnCollatz
