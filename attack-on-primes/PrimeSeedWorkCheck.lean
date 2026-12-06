import PrimeSeedAdmissibility

/-!
Native work target for both the unconditional primality endpoint and the
stronger results using the single fixed-seed primality axiom.

The commands below are unexecuted native work-check source. Printed
dependencies, successful compilation, and final certification are separate
observations; this source asserts none of those observations.
-/

#check PrimeSeedAdmissibility.RECORD_SUCCESSOR_PRIME
#check PrimeSeedAdmissibility.record_seed_admissible_of_prime
#check PrimeSeedAdmissibility.RECORD_SEEDED_ADMISSIBLE_PRIME
#check PrimeSeedAdmissibility.RECORD_SEEDED_LARGER_PRIME
#check PrimeSeedAdmissibility.RECORD_SEEDED_DIVISOR_CERTIFICATE
#check PrimeSeedAdmissibility.RECORD_SEEDED_PRIME_CHAIN

#print axioms PrimeSeedAdmissibility.RECORD_SUCCESSOR_PRIME
#print axioms PrimeSeedAdmissibility.MERSENNE_SEED_CANONICAL_PRIME_SUCCESSOR
#print axioms PrimeSeedAdmissibility.record_seed_admissible_of_prime
#print axioms PrimeSeedAdmissibility.RECORD_SEEDED_ADMISSIBLE_PRIME
#print axioms PrimeSeedAdmissibility.RECORD_SEEDED_LARGER_PRIME
#print axioms PrimeSeedAdmissibility.RECORD_SEEDED_DIVISOR_CERTIFICATE
#print axioms PrimeSeedAdmissibility.RECORD_SEEDED_PRIME_CHAIN
