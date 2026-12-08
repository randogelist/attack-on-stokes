# V34 finite admissibility and Euler-factor certificates

Status: `SOURCE_PREPARED_UNCOMPILED` unless an exact native release is recorded
elsewhere. This document does not promote source preparation into proof
evidence.

## Passed prerequisite

V34 Stage 1A is a scoped native work pass at:

```text
source:  a8f8325a31a192e257f2ae18d56940750bfa543c
target:  +MasterPackage.CurrentTopDownAuditV34Stage1A_uncompiled:leanArts
request: sieg-v34-stage1a-a8f8325a-e01-r1
run:     47979855568
job:     147186322020
exit:    0
jobs:    8695
```

## Active prerequisite

V34 Stage 1B is currently submitted at:

```text
source:  c59017809240ad5213c967a84160744e56495860
target:  +MasterPackage.CurrentTopDownAuditV34Stage1B_uncompiled:leanArts
request: sieg-v34-stage1b-c5901780-e01-r1
run:     47982183069
```

The immutable r1 source predates the later explicit unfolding of
`AffineForm.eval` in the uniqueness proof. The hardened source candidate is
contained at commit `a5b955a56a94e86eb66a62ef1c7376674fc8fada`.

## Exact finite certificate chain

For a finite affine system `S`, the prepared source records:

```text
Admissible(S)
  <-> every coefficient pair is primitive
      and every prime p <= |S| has an avoiding residue

  <-> every coefficient pair is primitive
      and localRootCount(S,p) < p for every prime p <= |S|

  <-> every coefficient pair is primitive
      and singularFactor(S,p) > 0 for every prime p <= |S|
```

The source modules are:

```text
MasterPackage.FiniteLocalObstruction_uncompiled
MasterPackage.FiniteRootCountCertificateV34_uncompiled
MasterPackage.FiniteLocalFactorCertificateV34_uncompiled
```

with audits:

```text
MasterPackage.CurrentTopDownAuditV34Stage1D_uncompiled
MasterPackage.CurrentTopDownAuditV34Stage1E_uncompiled
MasterPackage.CurrentTopDownAuditV34Stage1F_uncompiled
```

## Global local-factor normal form

The next source layer defines:

```lean
AllPrimeFactorPositivity S :=
  forall p, p.Prime -> 0 < S.singularFactor p

AllLocalFactorPositivity S :=
  forall p, 0 < S.singularFactor p
```

and prepares the exact identities:

```text
Admissible(S) <-> AllPrimeFactorPositivity(S)
              <-> AllLocalFactorPositivity(S)

AllPrimeFactorPositivity(S)
  <-> primitive coefficient pairs
      plus finitely many positive factors at primes p <= |S|
```

Source and audit:

```text
MasterPackage.GlobalLocalFactorCertificateV34_uncompiled
MasterPackage.CurrentTopDownAuditV34Stage1G_uncompiled
```

## Three equivalent finite correlation indexings

Above the staged V34 singular-series and stripping source, affine normalized
correlation has three prepared finite presentations:

```text
finite avoiding-residue certificates
finite root-count certificates
finite positive-factor certificates
```

The corresponding exact source-level normal forms are:

```text
Affine Hardy--Littlewood
  <-> finite-local normalized correlation
  <-> finite-root-count normalized correlation
  <-> finite-factor normalized correlation
```

Files and audits:

```text
MasterPackage.AffineFiniteLocalNormalFormV34_uncompiled
MasterPackage.CurrentTopDownAuditV34FiniteLocal_uncompiled

MasterPackage.AffineFiniteRootCountNormalFormV34_uncompiled
MasterPackage.CurrentTopDownAuditV34FiniteRootCount_uncompiled

MasterPackage.AffineFiniteFactorNormalFormV34_uncompiled
MasterPackage.CurrentTopDownAuditV34FiniteFactor_uncompiled
```

Each finite correlation law, together with the staged arithmetic, yields the
prepared consequences:

```text
affine tail
Dickson's conjecture
Twin Prime
```

No normalized-correlation limit is proved by these rewrites.

## Promotion boundary

```text
V34 Stage 1A native work pass: ESTABLISHED
V34 Stage 1B terminal result:  UNKNOWN
Stages 1C--1G:                 SOURCE PREPARED / _uncompiled
finite normal forms:           SOURCE PREPARED / _uncompiled
final certification:           NONE
database admission:            NONE
theorem-binary publication:    NONE
```
