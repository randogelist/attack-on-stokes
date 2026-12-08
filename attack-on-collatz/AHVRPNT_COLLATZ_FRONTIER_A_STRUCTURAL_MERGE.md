# AHVRPNT–Collatz structural merge with FRONTIER_A

Status: prepared source candidate. No local Lean, Lake, or kernel execution was performed.

## Structural identity

For every `DefectLexReturnCertificate27` whose local edge checker returns `true`,
`BadUncoveredSaturation27 C` is proved pointwise equivalent to the actual bad
predicate used by the frozen `FRONTIER_A` package.

A bad section orbit either encounters an uncovered first return, or every first
return is covered and strictly lowers the certificate's well-founded
phase/two-adic-defect measure. The latter cannot continue indefinitely.

## Native FRONTIER_A majorant

The common envelope is

```text
U_C(N,k) = density (BadUncoveredSaturation27 C) (N+1).
```

It is independent of `k` and equals `actualBadMass N`. Therefore it dominates
every actual restart-failure layer and supplies
`CollatzHardFrontier.ActualLayerMajorant U_C`.

`CofinalSaturatedBadUncoveredHarmonicSmall27 C` is definitionally shaped as the
existing `CollatzHardFrontier.CofinalDyadicMajorant U_C` condition.

The structure

```text
FrontierAUncoveredReturnExchangeWitness27
```

is converted into the exact frozen
`CollatzZeroDensityATier.FrontierMajorantCertificate`, then into
`CollatzActualProfile.ActualFrontier`.

## Public endpoints

```text
FRONTIER_A_STRUCTURAL_MERGE_OF_UNCOVERED_RETURN_EXCHANGE_27

FRONTIER_A_UNCOVERED_RETURN_EXCHANGE_27_IMPLIES_COLLATZ
```

The second theorem takes `ActualPredecessorDensity` explicitly. A separately
named literature wrapper consumes the isolated Mazur declaration from the
vendored zero-density package.

## Remaining analytic input

The Mellin/Dirichlet limit is not merely appended after `FRONTIER_A`. Its role
is to provide `CofinalSaturatedBadUncoveredHarmonicSmall27 C`, i.e. cofinal
smallness of the single common support envelope. The Abelian Mellin-to-harmonic
cutoff lemma remains the next analytical provider to formalize.
