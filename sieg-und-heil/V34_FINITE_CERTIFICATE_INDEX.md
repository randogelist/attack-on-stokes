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

## Passed prerequisite: Stage 1B

```text
source:    c59017809240ad5213c967a84160744e56495860
target:    +MasterPackage.CurrentTopDownAuditV34Stage1B_uncompiled:leanArts
request:   sieg-v34-stage1b-c5901780-e01-r1
scheduler: dff16ab7cdf0febfa6b515752a37044a9bad31aa
run:       47982183069
job:       147193955190
worker:    leaner-e-01
phase:     build
exit:      0
jobs:      8696
axioms:    propext, Classical.choice, Quot.sound
sorryAx:   not observed
```

Matching terminal release:

```text
randogelist/test/sieg-cycle/releases/master-v34-stage1b-r1.json
```

Passed declarations:

```lean
affine_root_exists
affine_root_unique
affine_eq_of_common_large_prime_root
```

Thus the following large-prime root arithmetic is work-checked:

```text
0 < slope < p -> one standard residue root modulo p
one positive slope has at most one standard residue root modulo p
common root above the squared coefficient envelope -> equal affine forms
```

## Active Stage 1C upper-bound audit

```text
generation: master-v34-stage1c-upper-r1
previous:   master-v34-stage1b-r1
source:     782051b33241bb99f5837449ea5be033a9e5d5d2
request:    sieg-v34-stage1c-upper-782051b3-e01-r1
scheduler:  c4e6034968ad3f75ad09818e566b43b773c79f03
run:        47985437702
worker:     leaner-e-01
target:     +MasterPackage.CurrentTopDownAuditV34Stage1CUpper_uncompiled:leanArts
```

At the single request-bound observation, the scheduler run was queued. No
second status read was made.

```text
request publication:   ACKNOWLEDGED
queue acknowledgement: OBSERVED
compiler execution:    NOT OBSERVED
terminal result:       UNKNOWN
native work pass:      NOT ESTABLISHED
```

The target isolates

```lean
localRootCount_le_card_of_large_prime
```

by injecting killed residue classes into affine forms through the passed root
uniqueness theorem.

## Stage 1C: exact large-prime root count

The identity

```text
localRootCount(S,p) = number of forms
```

has two independently auditable directions:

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
CurrentTopDownAuditV34Stage1CUpper_uncompiled   SUBMITTED
CurrentTopDownAuditV34Stage1CLower_uncompiled   NOT SUBMITTED
CurrentTopDownAuditV34Stage1C_uncompiled        NOT SUBMITTED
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

### Stage 1D — finite avoiding-residue criterion

```text
module: MasterPackage.FiniteLocalObstruction_uncompiled
audit:  MasterPackage.CurrentTopDownAuditV34Stage1D_uncompiled
source: f14bb49498be26fecc078d6a485203659bd25578
```

The primitive-coefficient field now reuses the already-passed Stage 1A theorem.
The remaining uncompiled content is primitive root uniqueness, finite root-count
control, and the finite obstruction equivalence.

### Stages 1E–1G

```text
FiniteRootCountCertificateV34_uncompiled
CurrentTopDownAuditV34Stage1E_uncompiled

FiniteLocalFactorCertificateV34_uncompiled
CurrentTopDownAuditV34Stage1F_uncompiled

GlobalLocalFactorCertificateV34_uncompiled
CurrentTopDownAuditV34Stage1G_uncompiled
```

These transport the same finite certificate through strict root-count and local
Euler-factor positivity formulations.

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

The direct decision term transports decidability through the correctly oriented
surrogate equivalence:

```text
FiniteEligibilityTable(S) <-> Eligible(S).
```

```text
source: 8efaf1a1218c6b9e4388829f8a596703b9a5564c
audit:  96ee3541cdbd661c31dd93759e5b7eeacce8ae07
```

## Stage 1I: Boolean certificate readouts

`FiniteEligibilityReadoutV34_uncompiled` transports Boolean success into:

```text
finite avoiding-residue eligibility
finite local-root-count eligibility
finite positive-factor eligibility
positivity of every prime local factor
positivity of the full totalized local-factor sequence
global admissibility
```

```text
source: 336e104a7269b4adcece3d9e6c6131b8f00101d8
audit:  cb0480d11992670efcbfc960a7806d42830f1bb4
```

## Stages 2A0, 2A and 2B

The exact large-prime factor rewrite is isolated before estimates:

```text
singularFactor(p)
  = (1 - |S|/p) / (1 - 1/p)^|S|
```

in:

```text
AffineLargePrimeFactorFormulaV34_uncompiled
CurrentTopDownAuditV34Stage2A0_uncompiled
```

The prepared analytic chain then remains:

```text
exact large-prime factor formula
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

Static inspection against the pinned Mathlib signatures confirmed the intended
uses of:

```text
Real.summable_log_one_add_of_summable
Real.hasProd_of_hasSum_log
HasProd.tprod_eq
```

No native pass is claimed for these stages.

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
V34 Stage 1B native work pass:     ESTABLISHED
V34 Stage 1C upper:                QUEUED AT SINGLE OBSERVATION
V34 Stage 1C upper terminal:       UNKNOWN
V34 Stage 1C lower/equality:       SOURCE PREPARED / _uncompiled
V34 Stages 1D--1I:                SOURCE PREPARED / _uncompiled
V34 Stages 2A0--3:                SOURCE PREPARED / _uncompiled
finite normal forms:               SOURCE PREPARED / _uncompiled
final certification:               NONE
database admission:                NONE
theorem-binary publication:        NONE
```
