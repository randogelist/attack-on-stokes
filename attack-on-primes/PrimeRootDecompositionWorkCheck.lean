import PrimeRootDecomposition

/-!
Native work-check source for the prime-root decomposition.
These commands have not been executed in the assistant workspace.
The generic endpoints are intended to have no dependency on the unrelated
fixed-seed axiom RECORD_SEED_IS_PRIME imported by the predecessor module.
-/

#check PrimeSeedAdmissibility.IsPrimeRoot
#check PrimeSeedAdmissibility.IsPrimeNonroot
#check PrimeSeedAdmissibility.primeStep_injective_on_primes
#check PrimeSeedAdmissibility.primeChain_eq_iterate
#check PrimeSeedAdmissibility.exists_prime_root_decomposition
#check PrimeSeedAdmissibility.prime_root_unique_decomposition
#check PrimeSeedAdmissibility.fromRootDepth_bijective
#check PrimeSeedAdmissibility.primeRootEquiv
#check PrimeSeedAdmissibility.primeRootChain_infinite
#check PrimeSeedAdmissibility.primeRootChains_disjoint
#check PrimeSeedAdmissibility.three_isPrimeRoot

#print axioms PrimeSeedAdmissibility.primeStep_injective_on_primes
#print axioms PrimeSeedAdmissibility.exists_prime_root_decomposition
#print axioms PrimeSeedAdmissibility.prime_root_unique_decomposition
#print axioms PrimeSeedAdmissibility.fromRootDepth_bijective
#print axioms PrimeSeedAdmissibility.primeRootEquiv
#print axioms PrimeSeedAdmissibility.primeRootChain_infinite
#print axioms PrimeSeedAdmissibility.primeRootChains_disjoint
#print axioms PrimeSeedAdmissibility.three_isPrimeRoot
