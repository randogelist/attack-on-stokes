# V34 Stage 1D assembly split

Status: `SOURCE_PREPARED_UNCOMPILED` unless an exact native release is recorded.
Source preparation is not a native work pass, final certification, database
admission, or theorem-binary publication.

## Stage 1D2 — global admissibility assembly

```text
module:
  MasterPackage.FiniteAdmissibilityAssemblyV34_uncompiled

audit:
  MasterPackage.CurrentTopDownAuditV34Stage1D2_uncompiled

source commits:
  module: d41dd3c59a33f0f389fabddd03bc0a51afbdaab3
  audit:  f0266e5b6aa426cdd922c90fca003be86fc58782
```

Declarations:

```lean
SmallPrimeAdmissibility
ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES
```

Principal identity:

```text
Admissible(S)
  <-> PrimitiveForms(S)
      and avoiding-residue checks for every prime p <= numberOfForms(S).
```

Prepared target:

```text
+MasterPackage.CurrentTopDownAuditV34Stage1D2_uncompiled:leanArts
```

## Stage 1D — eligibility packaging

The historical module is now a thin final facade:

```text
module:
  MasterPackage.FiniteLocalObstruction_uncompiled

module split commit:
  c424ea2ea6092876b30f80ab7772ea7258c4090e

audit:
  MasterPackage.CurrentTopDownAuditV34Stage1D_uncompiled

audit split commit:
  d0861dd954b51b70fadda76ff23e24d2f964d0b5
```

Declarations:

```lean
FiniteEligibleCheck
ELIGIBLE_IFF_FINITE_LOCAL_CHECK
```

Principal identity:

```text
Eligible(S)
  <-> Nonempty(S)
      and PositiveSlopes(S)
      and PrimitiveForms(S)
      and the finite small-prime avoiding-residue checks.
```

## Intended Worker 1 order

```text
Stage 1C equality
-> Stage 1D0 primitive-root uniqueness
-> Stage 1D1A primitive root-count upper bound
-> Stage 1D1B automatic avoiding residue
-> Stage 1D2 global admissibility assembly
-> Stage 1D eligibility packaging
-> Stage 1E finite root-count certificate
```

## Promotion boundary

```text
V33 complete public-frontier pass: ESTABLISHED
V34 Stage 1A pass:                 ESTABLISHED
V34 Stage 1B pass:                 ESTABLISHED
V34 Stage 1C upper pass:           ESTABLISHED
V34 Stage 1C lower pass:           ESTABLISHED
V34 Stage 1C equality:             ACTIVE ON WORKER 1 / TERMINAL UNKNOWN
V34 Stage 1D2 and Stage 1D:        SOURCE PREPARED / _uncompiled
final certification:               NONE
database admission:                NONE
theorem-binary publication:        NONE
```
