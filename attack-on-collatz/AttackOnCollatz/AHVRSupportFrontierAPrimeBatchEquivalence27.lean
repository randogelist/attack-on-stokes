import AttackOnCollatz.AHVRSupportFrontierAPrimeCertificate27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Exact checked-batch characterization of prime coalescence

An accepted batch at every finite cutoff contains, at cutoff `p`, an accepted
certificate for the prime input `p`. Therefore no restriction-compatibility
assumption is needed to recover the proposition-level prime descent statement.
-/

/-- Read the accepted batch at cutoff `p` to recover one strict coalescence
witness for the prime `p`. -/
theorem frontierAPrimeCoalescenceDescent27_of_checkedBatchFamily
    (hFamily : FrontierACheckedPrimeCoalescenceBatchFamily27) :
    FrontierAPrimeCoalescenceDescent27 := by
  intro p hp hpgt
  obtain ⟨batch, hChecked⟩ := hFamily p
  let i : ↥(frontierAPrimeCoalescenceInputs27 p) := by
    refine ⟨p, ?_⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, le_rfl⟩, hp⟩
    · exact hpgt
  have hBatchValid : batch.Valid :=
    (FrontierARawPrimeCoalescenceBatch27.check_eq_true_iff batch).1 hChecked
  have hValid :
      FrontierAValidPrimeCoalescenceCert27 p (batch.certificate i) :=
    hBatchValid i
  exact ⟨(batch.certificate i).q, hValid.1, hValid.2.1,
    (batch.certificate i).leftSteps,
    (batch.certificate i).rightSteps, hValid.2.2⟩

/-- Prime coalescence descent is exactly equivalent to existence of one
Boolean-accepted finite batch at every cutoff. -/
theorem FRONTIER_A_PRIME_COALESCENCE_DESCENT_IFF_CHECKED_BATCH_FAMILY :
    FrontierAPrimeCoalescenceDescent27 ↔
      FrontierACheckedPrimeCoalescenceBatchFamily27 := by
  constructor
  · exact checkedFrontierAPrimeCoalescenceBatchFamily27_of_descent
  · exact frontierAPrimeCoalescenceDescent27_of_checkedBatchFamily

end AttackOnCollatz
