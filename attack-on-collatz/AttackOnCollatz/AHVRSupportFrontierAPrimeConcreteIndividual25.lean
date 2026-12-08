import AttackOnCollatz.AHVRSupportFrontierAPrimeInterval27

set_option autoImplicit false

namespace AttackOnCollatz

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Every prime through `25` reaches one by an individually kernel-checked
generated certificate.  Each `decide` goal contains one prime orbit only. -/
theorem FRONTIER_A_PRIME_CUTOFF_25_INDIVIDUALLY_CERTIFIED :
    ∀ p : ℕ, Nat.Prime p → p ≤ 25 → ReachesOne p := by
  intro p hp hpLe
  by_cases hp2 : p = 2
  · subst p
    exact ⟨1, by norm_num [iterate, step]⟩
  · have hpgt : 2 < p := by
      have hpge : 2 ≤ p := hp.two_le
      omega
    interval_cases p <;> norm_num at hp
    all_goals
      apply frontierAPrime_reaches_one_of_generatedCertCheck
      decide

end AttackOnCollatz
