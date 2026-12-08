# FRONTIER_A uncovered-return exchange at modulus 27

For a finite checked defect certificate `C`, define the bad uncovered-return
support to consist of section points in `20 mod 27` whose genuine first return
matches no listed edge and which do not reach `1`.  Let
`BadUncoveredSaturation27 C` be its full forward-predecessor saturation.

The structural module proves, from `C.check = true`, that this saturated support
is exactly the actual positive Collatz bad set.  Covered first returns strictly
decrease the certificate's phase/two-adic-depth measure, so an infinite bad
return chain cannot avoid an uncovered source.

Its normalized harmonic mass is therefore a single layer-independent envelope:

```text
frontierAUncoveredEnvelope27 C N k
  = density (BadUncoveredSaturation27 C) (N + 1)
  = actualBadMass N.
```

Consequently the cofinal smallness premise

```text
CofinalSaturatedBadUncoveredHarmonicSmall27 C
```

provides one common cutoff controlling every active restart-failure layer and
yields `CollatzActualProfile.ActualFrontier` directly.

The modules are separated as follows:

- `AHVRSupportFrontierAExchange27`: support identity and structural FRONTIER_A
  witness;
- `AHVRSupportFrontierAClosure27`: explicit
  `ActualPredecessorDensity` receiver yielding `CollatzConjecture`;
- `AHVRSupportFrontierAEquivalence27`: exact conditional density equivalence;
- `AHVRSupportFrontierAPrime27`: AHVR prime-coalescence and nested certificate
  consequences;
- `AHVRSupportFrontierAMazur27`: literature-bound wrapper using the isolated
  Mazur predecessor-density declaration;
- `AHVRSupportFrontierAAudit27`: axiom-printing leaf for the structural and
  explicit-premise closure theorems.

The central conditional equivalence is:

```text
C.check = true
+ ActualPredecessorDensity
-----------------------------------------------
CofinalSaturatedBadUncoveredHarmonicSmall27 C
  ↔ CollatzConjecture
```

This is a formal-closure interface.  It does not construct an accepted concrete
finite certificate and does not discharge the predecessor-density input.
