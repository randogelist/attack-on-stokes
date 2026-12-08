# V34 Stage 1D micro-ribs

Status: `SOURCE_PREPARED_UNCOMPILED` unless an exact native release is recorded.
Source preparation is not a native work pass, final certification, database
admission, or theorem-binary publication.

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

Stage 1C upper:
  generation: master-v34-stage1c-upper-r1
  source:     782051b33241bb99f5837449ea5be033a9e5d5d2
  target:     +MasterPackage.CurrentTopDownAuditV34Stage1CUpper_uncompiled:leanArts
  phase:      restored
  exit:       0

Stage 1C lower:
  generation: master-v34-stage1c-lower-r1
  source:     261a98a3f4c93cc3cd89c3cfe2b1c88e263a6da5
  target:     +MasterPackage.CurrentTopDownAuditV34Stage1CLower_uncompiled:leanArts
  phase:      restored
  exit:       0
```

Stages 1A and 1B reported only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` was observed. The Stage 1C directional targets were
exact cache-restored work passes and emitted no fresh axiom transcript.

The Stage 1C equality audit is the active Worker 1 generation. It contains only
the antisymmetry assembly of the two passed inequalities.

## Stage 1D0 — primitive root uniqueness

```text
module:
  MasterPackage.FinitePrimitiveRootUniquenessV34_uncompiled

audit:
  MasterPackage.CurrentTopDownAuditV34Stage1D0_uncompiled

source commits:
  module creation: fb4bc3c2413e2cd82419c19a6a3934944622480c
  audit creation:  f3fb0f597c70d78004a3308846d13f660618baa9
```

Declarations:

```lean
PrimitiveForms
primitiveForms_of_admissible
root_unique_of_primitive
```

The primitive coefficient implication is delegated to the passed Stage 1A
`affine_coefficients_coprime` theorem. The remaining proof uses the same modular
intercept and slope cancellation pattern already accepted in the Stage 1B
native pass.

Prepared target:

```text
+MasterPackage.CurrentTopDownAuditV34Stage1D0_uncompiled:leanArts
```

## Stage 1D1A — primitive root-count upper bound

```text
module:
  MasterPackage.FinitePrimitiveRootCountUpperV34_uncompiled

audit:
  MasterPackage.CurrentTopDownAuditV34Stage1D1A_uncompiled

source commits:
  module: 33814999f9dd8d636b9780aade2d979d31a3b00a
  audit:  9d682b73bf4b5ed50ad7387835c3502797056e7f
```

Declaration:

```lean
localRootCount_le_card_of_primitive
```

This rib proves the single finite injection

```text
PrimitiveForms(S)
  -> localRootCount(S,p) <= numberOfForms(S)
```

for every prime `p`. The standard-range bounds are named explicitly before the
final call to `root_unique_of_primitive`, matching the passed Stage 1C upper
proof shape.

Prepared target:

```text
+MasterPackage.CurrentTopDownAuditV34Stage1D1A_uncompiled:leanArts
```

## Stage 1D1B — automatic avoiding residue

```text
module:
  MasterPackage.FinitePrimitiveAvoidingResidueV34_uncompiled

audit:
  MasterPackage.CurrentTopDownAuditV34Stage1D1B_uncompiled

source commits:
  module: c4b4de8e28786e64ad7ebb7fd33a46c92001ea83
  audit:  a1deb25da707793f6113591bc7609e7341d369a7
```

Declaration:

```lean
avoiding_residue_of_card_lt_prime
```

It converts the preceding cardinal bound into:

```text
PrimitiveForms(S) and numberOfForms(S) < p
  -> some residue modulo p is avoided by every form.
```

Prepared target:

```text
+MasterPackage.CurrentTopDownAuditV34Stage1D1B_uncompiled:leanArts
```

## Stage 1D1 compatibility facade

```text
module:
  MasterPackage.FinitePrimitiveRootCountV34_uncompiled

facade commit:
  dc3d94a3ca11673038a854dc09e89dae4b6440c4
```

The facade imports Stage 1D1A and Stage 1D1B and preserves the historical
namespace and theorem names used by all downstream certificate modules.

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

The aggregate performs only the finite small-prime assembly:

```text
Admissible(S)
  <-> PrimitiveForms(S)
      and avoiding-residue checks for primes p <= number of forms.
```

Prepared target:

```text
+MasterPackage.CurrentTopDownAuditV34Stage1D_uncompiled:leanArts
```

## Intended order on Worker 1

```text
Stage 1C equality
-> Stage 1D0 primitive root uniqueness
-> Stage 1D1A primitive root-count upper bound
-> Stage 1D1B automatic avoiding residue
-> Stage 1D finite-obstruction assembly
-> Stage 1E finite root-count certificate
-> Stage 1F finite positive-factor certificate
```

## Current promotion boundary

```text
V33 complete public-frontier pass: ESTABLISHED
V34 Stage 1A native work pass:     ESTABLISHED
V34 Stage 1B native work pass:     ESTABLISHED
V34 Stage 1C upper restored pass:  ESTABLISHED
V34 Stage 1C lower restored pass:  ESTABLISHED
V34 Stage 1C equality:             ACTIVE ON WORKER 1 / TERMINAL UNKNOWN
V34 Stage 1D0/1D1A/1D1B/1D:       SOURCE PREPARED / _uncompiled
final certification:               NONE
database admission:                NONE
theorem-binary publication:        NONE
```
