import AttackOnCollatz.AHVRSupportFrontierAPrimeInterval27

set_option autoImplicit false

namespace AttackOnCollatz

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Every prime in `[26,50]` reaches one by an individually kernel-checked
generated certificate. -/
theorem frontierA_primes_26_50_individually_certified
    {p : ℕ} (hp : Nat.Prime p) (hlo : 26 ≤ p) (hhi : p ≤ 50) :
    ReachesOne p := by
  interval_cases p <;> norm_num at hp
  all_goals
    apply frontierAPrime_reaches_one_of_generatedCertCheck
    decide

end AttackOnCollatz
