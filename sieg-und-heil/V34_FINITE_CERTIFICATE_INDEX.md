# V34 finite admissibility and Euler-factor certificates

Status: `SOURCE_PREPARED_UNCOMPILED` unless an exact native release is recorded
below. Source preparation is not proof evidence.

## Passed prerequisite: Stage 1A

```text
source:  a8f8325a31a192e257f2ae18d56940750bfa543c
target:  +MasterPackage.CurrentTopDownAuditV34Stage1A_uncompiled:leanArts
request: sieg-v34-stage1a-a8f8325a-e01-r1
run:     47979855568
job:     147186322020
exit:    0
jobs:    8695
axioms:  propext, Classical.choice, Quot.sound
sorryAx: not observed
```

This scoped pass covers primitive coefficients, ratio rigidity, and the finite
coefficient envelope. It is not a complete V34-frontier pass.

## Active prerequisite: Stage 1B r1

```text
source:  c59017809240ad5213c967a84160744e56495860
target:  +MasterPackage.CurrentTopDownAuditV34Stage1B_uncompiled:leanArts
request: sieg-v34-stage1b-c5901780-e01-r1
run:     47982183069
worker:  leaner-e-01
```

At the single request-bound observation, the assigned native job was queued.
Compiler execution and terminal result remain unknown.

The immutable r1 source predates the later explicit unfolding of
`AffineForm.eval` in the uniqueness proof. The exact hardened retry boundary is:

```text
source candidate: 2064e7c177f7a60dc543b2656f0a24a952e0e368
target:           +MasterPackage.CurrentTopDownAuditV34Stage1B_uncompiled:leanArts
request:          NOT SUBMITTED
```

This candidate also installs `Fact p.Prime` and `NeZero p` before the `ZMod p`
calculations. It is retained only as a retry source until r1 receives a matching
terminal release.

## Stage 1C: exact large-prime root count

The identity

```text
localRootCount(S,p) = number of forms
```

has been divided into two independently auditable injections:

```text
AffineRootCountUpperBoundV34_uncompiled
  localRootCount_le_card_of_large_prime

AffineRootCountLowerBoundV34_uncompiled
  card_le_localRootCount_of_large_prime
```

and one antisymmetry facade:

```text
AffineRootCountLocalArithmeticV34_uncompiled
  localRootCount_eq_card_of_large_prime
```

Prepared audits:

```text
CurrentTopDownAuditV34Stage1CUpper_uncompiled
CurrentTopDownAuditV34Stage1CLower_uncompiled
CurrentTopDownAuditV34Stage1C_uncompiled
```

All three paths import neither V32 nor V33.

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

  <-> singularFactor(S,p) > 0 for every prime p
  <-> singularFactor(S,p) > 0 for every natural p
```

Source modules and audits:

```text
FiniteLocalObstruction_uncompiled
CurrentTopDownAuditV34Stage1D_uncompiled

FiniteRootCountCertificateV34_uncompiled
CurrentTopDownAuditV34Stage1E_uncompiled

FiniteLocalFactorCertificateV34_uncompiled
CurrentTopDownAuditV34Stage1F_uncompiled

GlobalLocalFactorCertificateV34_uncompiled
CurrentTopDownAuditV34Stage1G_uncompiled
```

## Stage 1H: finite Boolean eligibility table

`FiniteEligibilityDecisionV34_uncompiled` replaces every eligibility quantifier
by one over an explicit finite type:

```text
forms:    subtype of S.forms
primes:   Fin (S.forms.card + 1)
residues: Fin p
```

It prepares:

```lean
ELIGIBLE_IFF_FINITE_TABLE
eligibleDecidable
finiteEligibilityDecision
finiteEligibilityDecision_eq_true_iff
finiteEligibilityDecision_eq_false_iff
```

The direct decision term now transports decidability through the correctly
oriented equivalence

```text
FiniteEligibilityTable(S) <-> Eligible(S).
```

Exact corrected source and audit boundaries:

```text
source: 8efaf1a1218c6b9e4388829f8a596703b9a5564c
audit:  96ee3541cdbd661c31dd93759e5b7eeacce8ae07
```

This is source-only; the Boolean checker has not received a native work pass.

## Stage 1I: Boolean certificate readouts

`FiniteEligibilityReadoutV34_uncompiled` transports one successful Boolean
result into every exact finite representation:

```text
finite avoiding-residue eligibility
finite local-root-count eligibility
finite positive-factor eligibility
positivity of every prime local factor
positivity of the full totalized local-factor sequence
```

It also extracts the global admissibility proof and pointwise strict positivity
of every literal local factor.

```text
source: 336e104a7269b4adcece3d9e6c6131b8f00101d8
audit:  cb0480d11992670efcbfc960a7806d42830f1bb4
```

No native pass is claimed.

## Stages 2A and 2B

Static inspection against the pinned Mathlib signatures confirms that the
prepared logarithmic-product route uses the available real lemmas with the
correct hypotheses:

```text
Real.summable_log_one_add_of_summable
Real.hasProd_of_hasSum_log
HasProd.tprod_eq
```

The prepared analytic chain remains:

```text
eventual exact local-root count
  -> |singularFactor(p) - 1| <= C_S / p^2
  -> Summable |singularFactor - 1|
  -> summable logarithms
  -> explicit positive HasProd witness
  -> genuine Multipliable and positive singular series
```

Files and audits:

```text
AffineSingularSeriesLocalFactorStage2AV34_uncompiled
CurrentTopDownAuditV34Stage2A_uncompiled

AffineSingularSeriesConvergenceStage2BV34_uncompiled
CurrentTopDownAuditV34Stage2B_uncompiled
```

No native pass is claimed for either stage.

## Finite correlation normal forms

Above the staged V34 singular-series and stripping source, affine normalized
correlation has three prepared finite presentations:

```text
finite avoiding-residue certificates
finite root-count certificates
finite positive-factor certificates
```

The source-level chain is:

```text
Affine Hardy--Littlewood
  <-> finite-local normalized correlation
  <-> finite-root-count normalized correlation
  <-> finite-factor normalized correlation
```

Each presentation, together with the staged arithmetic, yields the prepared
consequences:

```text
affine tail
Dickson's conjecture
Twin Prime
```

These are reformulations, not proofs of the normalized-correlation law.

## Promotion boundary

```text
V33 complete public-frontier pass: ESTABLISHED
V34 Stage 1A native work pass:     ESTABLISHED
V34 Stage 1B r1 terminal result:   UNKNOWN
V34 Stage 1B hardened retry:       PREPARED / NOT SUBMITTED
Stages 1C--1I:                     SOURCE PREPARED / _uncompiled
Stages 2A--3:                      SOURCE PREPARED / _uncompiled
finite normal forms:               SOURCE PREPARED / _uncompiled
final certification:               NONE
database admission:                NONE
theorem-binary publication:        NONE
```
