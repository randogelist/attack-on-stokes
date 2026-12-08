import AttackOnCollatz.AHVRSupportFrontierAPrimeBatchEquivalence27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Checked prime batches and prime-start Collatz

The all-cutoff Boolean batch family is exactly the assertion that every prime
start reaches one. The reverse implication uses the fixed smaller prime `2`;
the forward implication closes by strong induction on the certified smaller
prime.
-/

/-- Every prime shortcut orbit reaches one. -/
def FrontierAPrimeSupportCollatz27 : Prop :=
  ∀ p : ℕ, Nat.Prime p → ReachesOne p

/-- The shortcut two-cycle `{1,2}` is closed under iteration. -/
theorem frontierAIterate_mem_one_two27
    (t n : ℕ) (hn : n = 1 ∨ n = 2) :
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

/-- Once an orbit reaches one, every later shortcut tail still reaches one. -/
theorem frontierAIterate_tail_reaches_one27
    {n : ℕ} (hReach : ReachesOne n) (s : ℕ) :
    ReachesOne (iterate s n) := by
  obtain ⟨r, hr⟩ := hReach
  by_cases hsr : s ≤ r
  · refine ⟨r - s, ?_⟩
    rw [← iterate_add_constructive27]
    have hsum : s + (r - s) = r := Nat.add_sub_of_le hsr
    rw [hsum, hr]
  · have hrs : r ≤ s := by omega
    have hsum : r + (s - r) = s := Nat.add_sub_of_le hrs
    have htail : iterate s n = iterate (s - r) 1 := by
      calc
        iterate s n = iterate (r + (s - r)) n := by rw [hsum]
        _ = iterate (s - r) (iterate r n) :=
          iterate_add_constructive27 r (s - r) n
        _ = iterate (s - r) 1 := by rw [hr]
    rw [htail]
    rcases frontierAIterate_mem_one_two27 (s - r) 1 (Or.inl rfl) with
      hOne | hTwo
    · exact ⟨0, by simpa [iterate] using hOne⟩
    · exact ⟨1, by norm_num [iterate, step, hTwo]⟩

/-- Strict certified prime coalescence closes every prime start by strong
induction on the prime value. -/
theorem frontierAPrimeSupportCollatz27_of_coalescenceDescent
    (hDescent : FrontierAPrimeCoalescenceDescent27) :
    FrontierAPrimeSupportCollatz27 := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
      intro hp
      by_cases hp2 : p = 2
      · subst p
        exact ⟨1, by norm_num [iterate, step]⟩
      · have hpgt : 2 < p := by
          have hpge := hp.two_le
          omega
        obtain ⟨q, hqPrime, hqp, r, s, hMeet⟩ :=
          hDescent p hp hpgt
        have hqReach : ReachesOne q := ih q hqp hqPrime
        obtain ⟨k, hk⟩ := frontierAIterate_tail_reaches_one27 hqReach s
        refine ⟨r + k, ?_⟩
        rw [iterate_add_constructive27, hMeet]
        exact hk

/-- Prime-start Collatz supplies coalescence with the smaller prime `2` at the
common state `1`. -/
theorem frontierAPrimeCoalescenceDescent27_of_primeSupport
    (hPrime : FrontierAPrimeSupportCollatz27) :
    FrontierAPrimeCoalescenceDescent27 := by
  intro p hp hpgt
  obtain ⟨r, hr⟩ := hPrime p hp
  refine ⟨2, Nat.prime_two, hpgt, r, 1, ?_⟩
  rw [hr]
  norm_num [iterate, step]

/-- Prime-start Collatz is exactly strict prime coalescence descent. -/
theorem FRONTIER_A_PRIME_SUPPORT_IFF_COALESCENCE_DESCENT :
    FrontierAPrimeSupportCollatz27 ↔ FrontierAPrimeCoalescenceDescent27 :=
  ⟨frontierAPrimeCoalescenceDescent27_of_primeSupport,
    frontierAPrimeSupportCollatz27_of_coalescenceDescent⟩

/-- Prime-start Collatz is exactly existence of an accepted finite batch at
every cutoff. -/
theorem FRONTIER_A_PRIME_SUPPORT_IFF_CHECKED_BATCH_FAMILY :
    FrontierAPrimeSupportCollatz27 ↔
      FrontierACheckedPrimeCoalescenceBatchFamily27 :=
  Iff.trans FRONTIER_A_PRIME_SUPPORT_IFF_COALESCENCE_DESCENT
    FRONTIER_A_PRIME_COALESCENCE_DESCENT_IFF_CHECKED_BATCH_FAMILY

/-- Full shortcut Collatz implies the checked all-cutoff prime family. -/
theorem checkedFrontierAPrimeBatchFamily27_of_collatzConjecture
    (hCollatz : CollatzConjecture) :
    FrontierACheckedPrimeCoalescenceBatchFamily27 := by
  apply Iff.mp FRONTIER_A_PRIME_SUPPORT_IFF_CHECKED_BATCH_FAMILY
  intro p hp
  exact hCollatz p hp.pos

end AttackOnCollatz
