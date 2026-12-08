import AttackOnCollatz.AHVRSupportFrontierAPrimeCertificate27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- An accepted certificate whose smaller prime is `2` and whose right-hand
iterate count is zero proves that the source reaches one. -/
theorem reachesOne_of_validPrimeCoalescenceCert27_to_two
    {p : ℕ} {cert : FrontierARawPrimeCoalescenceCert27}
    (hValid : FrontierAValidPrimeCoalescenceCert27 p cert)
    (hq : cert.q = 2) (hRight : cert.rightSteps = 0) :
    ReachesOne p := by
  have hTwo : iterate cert.leftSteps p = 2 := by
    calc
      iterate cert.leftSteps p = iterate cert.rightSteps cert.q :=
        hValid.2.2
      _ = 2 := by simp [hq, hRight, iterate]
  refine ⟨cert.leftSteps + 1, ?_⟩
  rw [iterate_add_constructive27, hTwo]
  norm_num [iterate, step]

end AttackOnCollatz
