# V34 Stage 1G micro-ribs

Status: `SOURCE_PREPARED_UNCOMPILED`.

This index records the dependency split only. It does not promote source
preparation to a native work pass, final certification, database admission, or
theorem-binary publication.

## Stage 1G0 — global factor-positivity equivalence

```text
module:
  MasterPackage.GlobalLocalFactorPositivityEquivalenceV34_uncompiled

audit:
  MasterPackage.CurrentTopDownAuditV34Stage1G0_uncompiled

source commits:
  module: 1e3576d22e77f10e876fd9400fd66762ec2a2f9b
  audit:  985e6f082b2083bea8ebb247e929704c8737ea0b
```

Declarations:

```lean
AllPrimeFactorPositivity
AllLocalFactorPositivity
ADMISSIBLE_IFF_ALL_PRIME_FACTOR_POSITIVITY
ALL_PRIME_FACTOR_POSITIVITY_IFF_ALL_LOCAL_FACTOR_POSITIVITY
ADMISSIBLE_IFF_ALL_LOCAL_FACTOR_POSITIVITY
```

Principal chain:

```text
Admissible(S)
  <-> every prime local factor is strictly positive
  <-> every totalized local factor is strictly positive.
```

Prepared target:

```text
+MasterPackage.CurrentTopDownAuditV34Stage1G0_uncompiled:leanArts
```

## Stage 1G — finite reduction and eligibility assembly

```text
module:
  MasterPackage.GlobalLocalFactorCertificateV34_uncompiled

audit:
  MasterPackage.CurrentTopDownAuditV34Stage1G_uncompiled

source commits:
  module: 351f62a5956f2ec1de57029c74bd22a3d0f5a9a6
  audit:  f19ea4aa4686b039255a0977debe8ee8f22dc06d
```

Declarations:

```lean
ALL_PRIME_FACTOR_POSITIVITY_IFF_PRIMITIVE_AND_SMALL_FACTORS
ELIGIBLE_IFF_ALL_PRIME_FACTOR_POSITIVITY
ELIGIBLE_IFF_ALL_LOCAL_FACTOR_POSITIVITY
```

Prepared target:

```text
+MasterPackage.CurrentTopDownAuditV34Stage1G_uncompiled:leanArts
```

## Intended order

```text
Stage 1F0 factor positivity/root-count equivalence
-> Stage 1F finite positive-factor certificate assembly
-> Stage 1G0 global factor-positivity equivalence
-> Stage 1G finite reduction and eligibility assembly
-> Stage 1H finite Boolean eligibility table
```

## Promotion boundary

```text
V33 complete public-frontier pass: ESTABLISHED
V34 Stage 1A native work pass:     ESTABLISHED
V34 Stage 1B native work pass:     ESTABLISHED
V34 Stage 1C upper request:        QUEUED AT SINGLE OBSERVATION
V34 Stage 1C upper terminal:       UNKNOWN
V34 Stage 1G0/1G:                 SOURCE PREPARED / _uncompiled
final certification:               NONE
database admission:                NONE
theorem-binary publication:        NONE
```
