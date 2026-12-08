import AttackOnCollatz.AHVRSupportNestedExecutableCertificates
import AttackOnCollatz.TwoModNineCapture
import AttackOnCollatz.DefectLexCertificate27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Modulo-27 constructive bridge to the AHVR prime-support spine

The modulo-9/27 branch proves bad-orbit capture unconditionally and reduces
Collatz to well-foundedness of the first-return relation to `20 mod 27`.
This module translates those root Collatz conclusions into the ordinary-map,
prime-coalescence, and executable certificate interfaces developed by the
AHVR/Mazur support spine.
-/

/-- The constructive shortcut-map endpoint and the published ordinary-map
endpoint are the same proposition. -/
theorem collatzConjecture_iff_publishedOrdinaryCollatz :
    CollatzConjecture ↔ PublishedOrdinaryCollatz := by
  constructor
  · intro h n hn
    exact (publishedOrdinaryReachesOne_iff_shortcutReachability n).2
      (h n hn)
  · intro h n hn
    exact (publishedOrdinaryReachesOne_iff_shortcutReachability n).1
      (h n hn)

/-- Full shortcut Collatz makes every prime start belong to the good
orbit-minimum basin. -/
theorem primeSupportCollatz_of_collatzConjecture
    (hCollatz : CollatzConjecture) : PrimeSupportCollatz := by
  intro p hp
  have hpPos : 0 < p := by
    have hpTwo : 2 ≤ p := hp.two_le
    omega
  exact (orbitMinimum_eq_one_iff_reaches_one hpPos).2
    (hCollatz p hpPos)

/-- Full shortcut Collatz supplies strict coalescence descent through primes. -/
theorem primeCoalescenceDescent_of_collatzConjecture
    (hCollatz : CollatzConjecture) : PrimeCoalescenceDescent :=
  coalescenceDescent_of_primeSupportCollatz
    (primeSupportCollatz_of_collatzConjecture hCollatz)

/-- A Collatz proof yields a canonical checked prime-descent stream. -/
theorem nonempty_certificateCheckedRaw_of_collatzConjecture
    (hCollatz : CollatzConjecture) :
    Nonempty Certificate.CheckedRawPrimeDescentGenerator := by
  have hDescent : PrimeCoalescenceDescent :=
    primeCoalescenceDescent_of_collatzConjecture hCollatz
  have hAHVR : Nonempty PrimeCoalescenceCertificateGenerator :=
    primeCoalescenceDescent_iff_nonempty_certificateGenerator.mp hDescent
  have hCanonical : Nonempty Certificate.PrimeDescentGenerator :=
    nonempty_primeCoalescenceGenerator_iff_certificateGenerator.mp hAHVR
  exact nonempty_certificateGenerator_iff_checkedRaw.mp hCanonical

/-- A Collatz proof therefore yields a restriction-compatible tower of finite
Boolean-checked prime-coalescence batches. -/
theorem nonempty_nestedBatches_of_collatzConjecture
    (hCollatz : CollatzConjecture) :
    Nonempty NestedCheckedRawPrimeCoalescenceBatches :=
  nonempty_certificateCheckedRaw_iff_nestedBatches.mp
    (nonempty_certificateCheckedRaw_of_collatzConjecture hCollatz)

/-- The already proved unconditional capture theorem leaves only
well-foundedness of the first-return relation. -/
theorem WELLFOUNDED_FIRST_RETURN_27_IMPLIES_PUBLISHED_ORDINARY_COLLATZ
    (hWF : WellFounded FrontierSuper.FirstReturn27) :
    PublishedOrdinaryCollatz :=
  collatzConjecture_iff_publishedOrdinaryCollatz.mp
    (WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ_UNCONDITIONALLY hWF)

/-- First-return well-foundedness also supplies strict prime coalescence. -/
theorem primeCoalescenceDescent_of_wellFoundedFirstReturn27
    (hWF : WellFounded FrontierSuper.FirstReturn27) :
    PrimeCoalescenceDescent :=
  primeCoalescenceDescent_of_collatzConjecture
    (WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ_UNCONDITIONALLY hWF)

/-- First-return well-foundedness yields a compatible executable certificate
tower for the prime-support branch. -/
theorem nonempty_nestedBatches_of_wellFoundedFirstReturn27
    (hWF : WellFounded FrontierSuper.FirstReturn27) :
    Nonempty NestedCheckedRawPrimeCoalescenceBatches :=
  nonempty_nestedBatches_of_collatzConjecture
    (WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ_UNCONDITIONALLY hWF)

/-- The finite defect/valuation certificate closes Collatz without retaining a
separate bad-orbit capture hypothesis. -/
theorem DEFECT_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ_UNCONDITIONALLY
    (C : DefectLexReturnCertificate27) (hvalid : C.Valid) :
    CollatzConjecture :=
  DEFECT_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    badOrbitHitsTwentyModTwentySeven_unconditional C hvalid

/-- Explicit split between the executable edge check and the sole first-return
coverage theorem. -/
theorem CHECKED_DEFECT_LEX_RETURN_27_AND_COVERAGE_IMPLIES_COLLATZ
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true) (hcoverage : C.CoversFirstReturns) :
    CollatzConjecture :=
  DEFECT_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ_UNCONDITIONALLY
    C ⟨hcheck, hcoverage⟩

/-- Ordinary-map version of the finite modulo-27 defect certificate. -/
theorem DEFECT_LEX_RETURN_CERTIFICATE_27_IMPLIES_PUBLISHED_ORDINARY_COLLATZ
    (C : DefectLexReturnCertificate27) (hvalid : C.Valid) :
    PublishedOrdinaryCollatz :=
  collatzConjecture_iff_publishedOrdinaryCollatz.mp
    (DEFECT_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ_UNCONDITIONALLY
      C hvalid)

/-- The finite modulo-27 certificate yields the exact prime-support statement. -/
theorem primeCoalescenceDescent_of_defectLexReturnCertificate27
    (C : DefectLexReturnCertificate27) (hvalid : C.Valid) :
    PrimeCoalescenceDescent :=
  primeCoalescenceDescent_of_collatzConjecture
    (DEFECT_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ_UNCONDITIONALLY
      C hvalid)

/-- The finite modulo-27 certificate yields a compatible tower of executable
prime-coalescence certificates. -/
theorem nonempty_nestedBatches_of_defectLexReturnCertificate27
    (C : DefectLexReturnCertificate27) (hvalid : C.Valid) :
    Nonempty NestedCheckedRawPrimeCoalescenceBatches :=
  nonempty_nestedBatches_of_collatzConjecture
    (DEFECT_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ_UNCONDITIONALLY
      C hvalid)

/-- AHVR-facing name for the constructive cross-branch reduction. -/
theorem AHVRPNT_PRIME_SUPPORT_OF_CHECKED_DEFECT_LEX_RETURN_27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true) (hcoverage : C.CoversFirstReturns) :
    PrimeCoalescenceDescent :=
  primeCoalescenceDescent_of_collatzConjecture
    (CHECKED_DEFECT_LEX_RETURN_27_AND_COVERAGE_IMPLIES_COLLATZ
      C hcheck hcoverage)

end AttackOnCollatz
