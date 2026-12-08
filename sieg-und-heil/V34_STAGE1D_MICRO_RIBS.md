# V34 Stage 1D micro-ribs

Status: `SOURCE_PREPARED_UNCOMPILED`.

This index records the dependency split only. It does not promote source
preparation to a native work pass, final certification, database admission, or
theorem-binary publication.

## Passed prerequisites

```text
Stage 1A:
  generation: master-v34-stage1a-r1
  source:     a8f8325a31a192e257f2ae18d56940750bfa543c
  target:     +MasterPackage.CurrentTopDownAuditV34Stage1A_uncompiled:leanArts
  exit:       0

Stage 1B:
  generation: master-v34-stage1b-r1
  source:     c59017809240ad5213c967a84160744e56495860
  target:     +MasterPackage.CurrentTopDownAuditV34Stage1B_uncompiled:leanArts
  exit:       0
```

Both scoped audits reported only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` was observed.

## Stage 1D0 — primitive root uniqueness

```text
module:
  MasterPackage.FinitePrimitiveRootUniquenessV34_uncompiled

audit:
  MasterPackage.CurrentTopDownAuditV34Stage1D0_uncompiled

source commits:
  module: fb4bc3c2413e2cd82419c19a6a3934944622480c
  audit:  f3fb0f597c70d78004a3308846d13f660618baa9
```

Declarations:

```lean
PrimitiveForms
primitiveForms_of_admissible
root_unique_of_primitive
```

The primitive coefficient implication is delegated to the passed Stage 1A
`affine_coefficients_coprime` theorem. The remaining identity is uniqueness of
a standard residue root of one primitive affine form modulo a prime.

Prepared target:

```text
+MasterPackage.CurrentTopDownAuditV34Stage1D0_uncompiled:leanArts
```

## Stage 1D1 — primitive root-count control

```text
module:
  MasterPackage.FinitePrimitiveRootCountV34_uncompiled

audit:
  MasterPackage.CurrentTopDownAuditV34Stage1D1_uncompiled

source commits:
  module: 210bbf59d5de6b611340e7124437d4da7e97c1e4
  audit:  1160faa022ba3cc55fbe07a65f2510ebb1045ef2
```

Declarations:

```lean
localRootCount_le_card_of_primitive
avoiding_residue_of_card_lt_prime
```

This rib proves that killed residue classes inject into primitive affine forms,
then obtains an avoiding residue whenever the prime exceeds the number of
forms.

Prepared target:

```text
+MasterPackage.CurrentTopDownAuditV34Stage1D1_uncompiled:leanArts
```

## Stage 1D — finite-obstruction assembly

```text
module:
  MasterPackage.FiniteLocalObstruction_uncompiled

audit:
  MasterPackage.CurrentTopDownAuditV34Stage1D_uncompiled

source commits:
  module: c9e7661cde2a6fd1e9158bbf0a625ef7314b17f5
  audit:  612ed0b3e46516ac061a8fd5f8a6dcf3cc35c306
```

Declarations:

```lean
SmallPrimeAdmissibility
FiniteEligibleCheck
ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES
ELIGIBLE_IFF_FINITE_LOCAL_CHECK
```

The aggregate file now performs only the finite small-prime assembly:

```text
Admissible(S)
  <-> PrimitiveForms(S)
      and avoiding-residue checks for primes p <= number of forms
```

Prepared target:

```text
+MasterPackage.CurrentTopDownAuditV34Stage1D_uncompiled:leanArts
```

## Intended order

```text
Stage 1D0 primitive root uniqueness
-> Stage 1D1 primitive root-count control
-> Stage 1D finite-obstruction assembly
-> Stage 1E finite root-count certificate
-> Stage 1F finite positive-factor certificate
```

## Current promotion boundary

```text
V33 complete public-frontier pass: ESTABLISHED
V34 Stage 1A native work pass:     ESTABLISHED
V34 Stage 1B native work pass:     ESTABLISHED
V34 Stage 1C upper request:        QUEUED AT SINGLE OBSERVATION
V34 Stage 1C upper terminal:       UNKNOWN
V34 Stage 1D0/1D1/1D:             SOURCE PREPARED / _uncompiled
final certification:               NONE
database admission:                NONE
theorem-binary publication:        NONE
```
