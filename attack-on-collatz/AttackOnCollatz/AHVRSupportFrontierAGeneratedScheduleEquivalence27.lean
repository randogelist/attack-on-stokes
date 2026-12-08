import AttackOnCollatz.AHVRSupportFrontierAGeneratedSchedule27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Exact schedule representation of the generated finite-check family

The all-cutoff family and one cofinal schedule carry the same information.  In
the reverse direction the canonical schedule uses cutoff `j` at stage `j` and
chooses one successful fuel supplied by the family.
-/

/-- Canonical schedule extracted from one successful generated batch at every
finite cutoff. -/
noncomputable def frontierAGeneratedPrimeBatchSchedule27OfFamily
    (hFamily : FrontierAGeneratedPrimeCoalescenceBatchFamily27) :
    FrontierAGeneratedPrimeBatchSchedule27 where
  cutoff := fun j => j
  fuel := fun j => Classical.choose (hFamily j)
  cofinal := fun X => ⟨X, le_rfl⟩
  checked := fun j => Classical.choose_spec (hFamily j)

/-- The canonical schedule recovers the supplied family. -/
theorem nonempty_frontierAGeneratedPrimeBatchSchedule27_of_family
    (hFamily : FrontierAGeneratedPrimeCoalescenceBatchFamily27) :
    Nonempty FrontierAGeneratedPrimeBatchSchedule27 :=
  ⟨frontierAGeneratedPrimeBatchSchedule27OfFamily hFamily⟩

/-- A schedule gives the all-cutoff generated family. -/
theorem frontierAGeneratedPrimeBatchFamily27_of_nonemptySchedule
    (hSchedule : Nonempty FrontierAGeneratedPrimeBatchSchedule27) :
    FrontierAGeneratedPrimeCoalescenceBatchFamily27 := by
  rcases hSchedule with ⟨S⟩
  exact S.batchFamily

/-- Exact schedule/family equivalence. -/
theorem NONEMPTY_GENERATED_PRIME_BATCH_SCHEDULE_IFF_BATCH_FAMILY_27 :
    Nonempty FrontierAGeneratedPrimeBatchSchedule27 ↔
      FrontierAGeneratedPrimeCoalescenceBatchFamily27 :=
  ⟨frontierAGeneratedPrimeBatchFamily27_of_nonemptySchedule,
    nonempty_frontierAGeneratedPrimeBatchSchedule27_of_family⟩

/-- Prime-start Collatz is exactly nonemptiness of the cofinal generated
finite-check schedule type. -/
theorem FRONTIER_A_PRIME_SUPPORT_IFF_NONEMPTY_GENERATED_SCHEDULE_27 :
    FrontierAPrimeSupportCollatz27 ↔
      Nonempty FrontierAGeneratedPrimeBatchSchedule27 :=
  FRONTIER_A_PRIME_SUPPORT_IFF_GENERATED_BATCH_FAMILY.trans
    NONEMPTY_GENERATED_PRIME_BATCH_SCHEDULE_IFF_BATCH_FAMILY_27.symm

end AttackOnCollatz
