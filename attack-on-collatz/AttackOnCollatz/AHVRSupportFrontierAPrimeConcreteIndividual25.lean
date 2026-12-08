import AttackOnCollatz.AHVRSupportFrontierAPrimeInterval27

set_option autoImplicit false

namespace AttackOnCollatz

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The concrete generated certificate for prime `3` is accepted. -/
theorem frontierAPrime3_generated_check :
    FrontierACheckPrimeCoalescenceCert27 3
      (frontierAGeneratedPrimeIntervalCert27 200 3) = true := by
  decide

/-- The concrete generated certificate for prime `5` is accepted. -/
theorem frontierAPrime5_generated_check :
    FrontierACheckPrimeCoalescenceCert27 5
      (frontierAGeneratedPrimeIntervalCert27 200 5) = true := by
  decide

/-- The concrete generated certificate for prime `7` is accepted. -/
theorem frontierAPrime7_generated_check :
    FrontierACheckPrimeCoalescenceCert27 7
      (frontierAGeneratedPrimeIntervalCert27 200 7) = true := by
  decide

/-- The concrete generated certificate for prime `11` is accepted. -/
theorem frontierAPrime11_generated_check :
    FrontierACheckPrimeCoalescenceCert27 11
      (frontierAGeneratedPrimeIntervalCert27 200 11) = true := by
  decide

/-- The concrete generated certificate for prime `13` is accepted. -/
theorem frontierAPrime13_generated_check :
    FrontierACheckPrimeCoalescenceCert27 13
      (frontierAGeneratedPrimeIntervalCert27 200 13) = true := by
  decide

/-- The concrete generated certificate for prime `17` is accepted. -/
theorem frontierAPrime17_generated_check :
    FrontierACheckPrimeCoalescenceCert27 17
      (frontierAGeneratedPrimeIntervalCert27 200 17) = true := by
  decide

/-- The concrete generated certificate for prime `19` is accepted. -/
theorem frontierAPrime19_generated_check :
    FrontierACheckPrimeCoalescenceCert27 19
      (frontierAGeneratedPrimeIntervalCert27 200 19) = true := by
  decide

/-- The concrete generated certificate for prime `23` is accepted. -/
theorem frontierAPrime23_generated_check :
    FrontierACheckPrimeCoalescenceCert27 23
      (frontierAGeneratedPrimeIntervalCert27 200 23) = true := by
  decide

/-- Every prime through `25` reaches one by an individually checked generated
certificate. -/
theorem FRONTIER_A_PRIME_CUTOFF_25_INDIVIDUALLY_CERTIFIED :
    ∀ p : ℕ, Nat.Prime p → p ≤ 25 → ReachesOne p := by
  intro p hp hpLe
  by_cases hp2 : p = 2
  · subst p
    exact ⟨1, by norm_num [iterate, step]⟩
  · have hpgt : 2 < p := by
      have hpge : 2 ≤ p := hp.two_le
      omega
    have hcheck :
        FrontierACheckPrimeCoalescenceCert27 p
          (frontierAGeneratedPrimeIntervalCert27 200 p) = true := by
      interval_cases p <;> norm_num at hp ⊢
      · exact frontierAPrime3_generated_check
      · exact frontierAPrime5_generated_check
      · exact frontierAPrime7_generated_check
      · exact frontierAPrime11_generated_check
      · exact frontierAPrime13_generated_check
      · exact frontierAPrime17_generated_check
      · exact frontierAPrime19_generated_check
      · exact frontierAPrime23_generated_check
    have hValid :
        FrontierAValidPrimeCoalescenceCert27 p
          (frontierAGeneratedPrimeIntervalCert27 200 p) :=
      (frontierACheckPrimeCoalescenceCert27_eq_true_iff p
        (frontierAGeneratedPrimeIntervalCert27 200 p)).1 hcheck
    exact reachesOne_of_validPrimeCoalescenceCert27_to_two hValid rfl rfl

end AttackOnCollatz
