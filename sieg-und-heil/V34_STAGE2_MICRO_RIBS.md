# V34 Stage 2 analytic micro-ribs

Status: `SOURCE_PREPARED_UNCOMPILED`.

This index records dependency boundaries only. It does not promote source
preparation to a native work pass, final certification, database admission, or
theorem-binary publication.

## Passed prerequisites

```text
Stage 1A:
  generation: master-v34-stage1a-r1
  exit:       0

Stage 1B:
  generation: master-v34-stage1b-r1
  exit:       0
```

The active Stage 1C upper request remains scheduler-queued and unverified.

## Stage 2A0 — exact large-prime factor formula

```text
module:
  MasterPackage.AffineLargePrimeFactorFormulaV34_uncompiled

audit:
  MasterPackage.CurrentTopDownAuditV34Stage2A0_uncompiled
```

Declarations:

```lean
singularFactor_eq_card_formula_of_large_prime
largePrimeFactorDenominator_pos
primeFactorNumerator_pos
```

Principal identity:

```text
singularFactor(S,p)
  = (1 - numberOfForms(S)/p)
      / (1 - 1/p)^(numberOfForms(S))
```

## Stage 2A1 — Bernoulli bounds

```text
module:
  MasterPackage.AffineBernoulliBoundsV34_uncompiled

audit:
  MasterPackage.CurrentTopDownAuditV34Stage2A1_uncompiled

source commits:
  module: 66188ad6d5efb195e356f2d359fa17b120e3fa11
  audit:  b496ed23dc88cbdff170ae137b2f2ad836c65052
```

Declarations:

```lean
one_sub_pow_ge_linear
one_sub_pow_le_quadratic
```

This rib contains only real-variable power inequalities and has no affine
root-count or Euler-product dependency.

## Stage 2A2 — one-sided large-prime factor estimates

```text
module:
  MasterPackage.AffineLargePrimeFactorBoundsV34_uncompiled

audit:
  MasterPackage.CurrentTopDownAuditV34Stage2A2_uncompiled

source commits:
  module: 22274c6581fd2163311ca48b0827d69fe77b1626
  audit:  a48120406065fe79632867b6990c35067d0b1908
```

Declarations:

```lean
singularFactor_le_one_of_large_prime
singularFactor_lower_defect_bound_of_large_prime
```

The lower-defect proof now starts from the exact cardinality-model factor rather
than carrying the local-root-count term through the real calculation.

## Stage 2A — absolute defect facade

```text
module:
  MasterPackage.AffineSingularSeriesLocalFactorStage2AV34_uncompiled

source commit:
  7091700cb650320e49ea4bb426ba36edd633eb91
```

The historical namespace is preserved. The facade reuses the Stage 1E--1G
local-positivity chain and adds only:

```lean
singularFactor_abs_defect_of_large
```

The resulting estimate is:

```text
|singularFactor(S,p) - 1| <= C_S / p^2
```

outside the finite coefficient-envelope head.

## Stage 2B0 — absolute defect summability

```text
module:
  MasterPackage.AffineSingularFactorSummabilityV34_uncompiled

audit:
  MasterPackage.CurrentTopDownAuditV34Stage2B0_uncompiled

source commits:
  module: 66a2fbf17c1efd902fcd7152cb39b433e053a79c
  audit:  933e02e8cf157a4177e15d698de0259241a12890
```

Declaration:

```lean
ELIGIBLE_SINGULAR_FACTOR_ABS_SUMMABLE
```

This rib performs only the finite-head removal and comparison with the real
p-series of exponent two.

## Stage 2B1 — genuine positive Euler product

```text
module:
  MasterPackage.AffineSingularSeriesProductV34_uncompiled

audit:
  MasterPackage.CurrentTopDownAuditV34Stage2B1_uncompiled

source commits:
  module: e669ee46a54739f022ae4235a8b215ac091947ad
  audit:  ff7d75eda01fb7d46f521ca20cd067ff6bd2c6d0
```

Declarations:

```lean
ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE
ELIGIBLE_SINGULAR_SERIES_CONVERGES
ELIGIBLE_SINGULAR_SERIES_POSITIVE
```

The chain is:

```text
Summable |F(p)-1|
  -> Summable (F(p)-1)
  -> Summable log F(p)
  -> explicit HasProd F(exp(sum log F))
  -> genuine Multipliable F
  -> positive literal singular-series value
```

Historical Stage 2B facade commit:

```text
4d6582ee2fe0e83daa66987b1bf2edba527260cd
```

## Stage 2C0 — theoremic providers

```text
module:
  MasterPackage.AffineNativeProvidersStage2C0V34_uncompiled

audit:
  MasterPackage.CurrentTopDownAuditV34Stage2C0_uncompiled

source commits:
  module: 6e6c7ab24afd7f4ab7f3070b01aa523e7af17c1c
  audit:  ea3707617cf70aa948d4499bf459ee1cfab01dc5
```

Declarations:

```lean
NATIVE_AFFINE_SINGULAR_SERIES_SECTOR
NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE
```

This is the first V34 analytic rib that intentionally imports V32. It does not
import V33.

## Stage 2C1 — normalized-correlation reduction

```text
module:
  MasterPackage.AffineCorrelationReductionStage2C1V34_uncompiled

audit:
  MasterPackage.CurrentTopDownAuditV34Stage2C1_uncompiled

source commits:
  module: 27887e036400c4cf7f68d634653f712374ea7cee
  audit:  58ddaf74f300b5c53446a48daf14a23ca1f50e93
```

Declarations:

```lean
NORMALIZED_AFFINE_CORRELATION_TO_AFFINE_TAIL
AFFINE_HARDY_LITTLEWOOD_IFF_NORMALIZED_CORRELATION
```

## Stage 2C2 — Dickson and Twin Prime consequences

```text
module:
  MasterPackage.AffineCorrelationConsequencesStage2C2V34_uncompiled

audit:
  MasterPackage.CurrentTopDownAuditV34Stage2C2_uncompiled

source commits:
  module: b39b7129d95e55bb46433729c52169481c61483b
  audit:  ddf62888d1aacec8fa8861fa021ea9e85ba80fce
```

The corrected module explicitly opens the affine-correlation and arithmetic-
specialisation namespaces used by the original monolithic proof.

Declarations:

```lean
NORMALIZED_AFFINE_CORRELATION_TO_DICKSON
NORMALIZED_AFFINE_CORRELATION_TO_TPC
```

The historical Stage 2C facade was introduced at:

```text
e761cdfd1e6c842897c912994d801f04ce242b66
```

The corrected complete Stage 2 source boundary is:

```text
b39b7129d95e55bb46433729c52169481c61483b
```

## Intended native order

```text
Stage 2A0 exact factor formula
-> Stage 2A1 Bernoulli bounds
-> Stage 2A2 one-sided factor estimates
-> Stage 2A absolute defect facade
-> Stage 2B0 absolute defect summability
-> Stage 2B1 genuine positive Euler product
-> Stage 2B facade
-> Stage 2C0 theoremic providers
-> Stage 2C1 normalized-correlation reduction
-> Stage 2C2 Dickson and Twin Prime consequences
-> Stage 2C facade
```

## Promotion boundary

```text
V33 complete public-frontier pass: ESTABLISHED
V34 Stage 1A native work pass:     ESTABLISHED
V34 Stage 1B native work pass:     ESTABLISHED
V34 Stage 1C upper request:        QUEUED AT SINGLE OBSERVATION
V34 Stage 1C upper terminal:       UNKNOWN
V34 Stage 2 micro-ribs:            SOURCE PREPARED / _uncompiled
final certification:               NONE
database admission:                NONE
theorem-binary publication:        NONE
```
