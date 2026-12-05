# Frontier Collatz: finite port, 2026-12-05

Status: source candidates only, not a native work pass or final certificate.
No Lean, Lake, local kernel audit or explicit hashing executed.

The parity/affine proofs are directly adapted from the user-provided
COLLATZ_HEAVY_PREFIX_COUNT_LEAN_v0_5_0 source archive (AffinePrefix,
ParityBinomial, HeavyPrefixCount). Exact theorem types and local definitions
were compared statically. Native proof reuse has not been established.

New modules:
- PrefixIdentities: native_prefix_input, weighted_oddCount_sum,
  heavyResidues_weighted_card, iterate_lower, iterate_upper.
- MinimumCoupling: actual orbit minimum attained and bounded by each iterate;
  prefix removal below a barrier; early-merge equality of actual minima;
  a finite sufficient witness for equality.
- FiniteReindex: native_finite_reindexing, exact identities for the three
  sampling laws.
- NativeClosure: receiving theorem removes PrefixInput and FiniteReindexing
  as external premises.

The new theorem is conditional on actual RH, Coalescence2026,
PrimeResidueUpper, PrimeCountLower, SelbergFromRH, ChebyshevFromRH,
DynamicsAdapter and ArithmeticAdapter. In particular it is not an
AHVRPNT-alone proof, and its remaining adapters are nontrivial. The AHVRPNT
standing sharp-reconstruction hypothesis is not substituted for RH.

The abstract of arXiv:2611.39424 (Petojević–Tamura, 29 November 2026) confirms
the uniform balanced-coalescence estimate. The full paper could not be
reopened; the exact local residue specialization remains an explicit
literature premise. It is not treated as independently audited.
Only 2026 arXiv publications count as frontier research.

Next: prove the periodic balanced-merge residue test from the affine
identities; derive the dyadic cover/count bounds at the selected two
iteration scales; then establish the pure arithmetic window L1 adapter.
The native worker must be explicitly assigned before compilation.
