# AHVRPNT–Collatz modulo-27 bridge

Status: B-Tier conditional Lean assembly. No axiom, `sorry`, or `admit` is
introduced by this layer. Native compilation remains request-bound.

## Integrated constructive branch

The support branch now includes the `frontier-super-cofinal` local dependency
and the following root modules:

```text
AttackOnCollatz/Constructive27.lean
AttackOnCollatz/ResidueAutomaton27.lean
AttackOnCollatz/ResiduePotential27.lean
AttackOnCollatz/ResiduePhase27.lean
AttackOnCollatz/DyadicAffine27.lean
AttackOnCollatz/AffineDefectValuation.lean
AttackOnCollatz/SectionExcursion27.lean
AttackOnCollatz/TwoModNineCapture.lean
AttackOnCollatz/DefectLexCertificate27.lean
AttackOnCollatz/AHVRSupportTwentySevenBridge.lean
```

## Unconditional capture

The modulo-9 residue/valuation argument proves that every positive shortcut
orbit reaches `2 mod 9`. Refinement modulo `27`, together with the certified
interior excursion theorem, proves

```text
badOrbitHitsTwentyModTwentySeven_unconditional
```

without a Monks-style capture premise. Consequently,

```text
WellFounded FrontierSuper.FirstReturn27
  -> CollatzConjecture
  -> PublishedOrdinaryCollatz.
```

## Finite defect/valuation certificate

`DefectLexReturnCertificate27` contains finite state data:

```text
phaseRank
state-dependent affine defect coefficients
finite first-return edge list
edge kind, dyadic exponent, and odd multiplier
```

Its Boolean checker verifies all finite edge inequalities and parity data. The
separate proposition

```text
C.CoversFirstReturns
```

states that every actual first return is represented by a listed edge and
satisfies its exact dynamic transport equation.

The bridge proves

```text
C.check = true
+ C.CoversFirstReturns
-> CollatzConjecture
-> PublishedOrdinaryCollatz
-> PrimeCoalescenceDescent
-> Nonempty NestedCheckedRawPrimeCoalescenceBatches.
```

Thus the earlier abstract unsupported-prime capture obligation is replaced by
one concrete first-return coverage theorem. The bad-orbit capture component is
already discharged by the finite modulo-9/27 argument.

## Public endpoints

```text
collatzConjecture_iff_publishedOrdinaryCollatz

WELLFOUNDED_FIRST_RETURN_27_IMPLIES_PUBLISHED_ORDINARY_COLLATZ

DEFECT_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ_UNCONDITIONALLY

CHECKED_DEFECT_LEX_RETURN_27_AND_COVERAGE_IMPLIES_COLLATZ

DEFECT_LEX_RETURN_CERTIFICATE_27_IMPLIES_PUBLISHED_ORDINARY_COLLATZ

primeCoalescenceDescent_of_defectLexReturnCertificate27

nonempty_nestedBatches_of_defectLexReturnCertificate27

AHVRPNT_PRIME_SUPPORT_OF_CHECKED_DEFECT_LEX_RETURN_27
```

## Exact remaining frontier

The finite checker does not prove complete coverage of all arithmetic
first-return branches. The substantive residual statement is exactly

```text
DefectLexReturnCertificate27.CoversFirstReturns C.
```

A native work pass would verify only the conditional Lean composition and the
finite checker interfaces at the exact submitted revision. It would not
construct a valid certificate, prove its coverage theorem, or establish an
unconditional Collatz theorem.
