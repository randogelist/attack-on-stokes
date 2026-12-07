import AttackOnCollatz.AHVRBasinPrime
import AttackOnCollatz.PrimeDefectMajorant

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Constructive closure of the two remaining global obligations.

The first input supplies finite AHVR/Mazur selector windows with a certified
prime in every admissible basin. The second input eliminates every unsupported
prime through a finite natural-ranked defect system. All orbit transfer,
modulo-three escape, and prime induction are internal to the certificate spine. -/
theorem COLLATZ_FROM_EFFECTIVE_AHVRPNT_AND_PRIME_DEFECT_MAJORANT
    {k : ℕ}
    (ahvr : Certificate.EffectiveAHVRPNTBasinPrime)
    (majorant : Certificate.PrimeDefectMajorant k) :
    Certificate.PositiveCollatz :=
  COLLATZ_FROM_BASIN_PRIMES_AND_PRIME_DEFECT_MAJORANT
    (Certificate.BasinPrimeWindowGenerator.toBasinPrimeGenerator ahvr)
    majorant

/-- Frozen A-Tier front door for the constructive certificate program. This is
a sound receiving theorem; it does not manufacture either global certificate. -/
theorem COLLATZ_A_TIER_CONSTRUCTIVE_CERTIFICATE_CLOSURE
    {k : ℕ}
    (ahvr : Certificate.EffectiveAHVRPNTBasinPrime)
    (majorant : Certificate.PrimeDefectMajorant k) :
    Certificate.PositiveCollatz :=
  COLLATZ_FROM_EFFECTIVE_AHVRPNT_AND_PRIME_DEFECT_MAJORANT ahvr majorant

end AttackOnCollatz
