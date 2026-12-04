# D1 time-trace interface

## Canonical source

```text
LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D1TimeTrace.lean
```

The theorem

```lean
D1Transfer.eqOn_closed_prefix_of_ae_eq
```

states that two scalar functions on `[0,T]`, with `T > 0`, agree everywhere on the closed interval when they are continuous there and agree almost everywhere for Lebesgue measure restricted to that interval.

It is a direct wrapper around `MeasureTheory.Measure.eqOn_Icc_of_ae_eq`. The distinct-endpoint condition is supplied by `T > 0`. The theorem selects no representative and performs no PDE identification by itself.

## Role in D1-TRANSFER

A comparison limit is often first identified with the native solution only almost everywhere in time and space. To recover all-time trace equality:

1. choose a smooth compactly supported spatial test `φ`;
2. pair both velocity representatives with `φ`;
3. prove the two scalar pairings are continuous on a closed prefix—typically by weak temporal continuity for the limit and smoothness for the native solution;
4. obtain almost-everywhere equality of those pairings, for example from Fubini and the space-time identification;
5. apply `eqOn_closed_prefix_of_ae_eq`;
6. repeat over the chosen separating test family.

This yields equality of spatial distributions at each time once the representative and separating-family hypotheses are supplied. Equality of continuous spatial representatives follows on slices where both representatives have that regularity.

## Remaining assembly

The migrated theorem does **not** yet establish:

- weak temporal continuity for the selected whole-plane or comparison representative;
- one common representative valid for every spatial test;
- separation of the selected vector fields from scalar probe equality;
- pressure equality or gauge normalization;
- the complete native `Euclidean.Regular` or periodic solution contract.

The theorem is therefore a reusable D1 bridge input, not a physical domain-transfer theorem.

## Evidence boundary

The former research copy had no compiler receipt in its directory. This migration is a static source move. It is not a native work pass, final certification, database admission, or published binary.
