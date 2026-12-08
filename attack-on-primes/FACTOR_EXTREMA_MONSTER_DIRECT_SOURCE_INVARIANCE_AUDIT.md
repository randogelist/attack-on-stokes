# FACTOR-EXTREMA MONSTER — DIRECT SOURCE-INVARIANCE AUDIT

Branch: `main`  
Target: A-Tier  
Exact native candidate: `eef10a424e2656d351f9c9b9c12aa38f58808783`  
Request: `monster-direct-propdata-eef10a42-e01-r1`  
Worker: `leaner-e-01`  
Classification: `STATIC_AUDIT_NOT_NATIVE_VERIFICATION`

## 1. Preferred certification surface

The theorem under review is:

```lean
FactorExtrema.Monster.MONSTER_THEOREM
  {n : ℕ} (hn : 1 < n) :
  FactorExtrema.Monster.ConcreteMonsterPackage n
```

The preferred work-check is:

```text
+FactorExtremaMonsterDirectRootWorkCheck:leanArts
```

It imports the public theorem directly and excludes the optional canonical,
exact-canonical, terminal, generic-receiver, and receiver-compatibility layers.

## 2. Exact project dependency chain

```text
FactorExtremaMonsterDirectRootWorkCheck
  -> FactorExtremaMonsterConcrete
      -> FactorExtremaMonsterWellFounded
          -> FactorExtremaMonsterSemantics
              -> FactorExtremaStructural
```

The public theorem is assembled from:

```text
STRUCTURAL_FACTOR_EXTREMA
LEAST_PRIME_PEEL_GATE_PROOF
GREATEST_PRIME_PEEL_GATE_PROOF
MULTIPLICATIVE_BV_DESCENT_GATE_PROOF
ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF
EXPLICIT_COLLAPSE_GATE_PROOF
```

No arbitrary specification, gate-class premise, selected integer, free
assembly implication, dummy gate, or theorem-equivalent assumption appears in
this route.

## 3. Source invariance

Static GitHub readback compared the exact native candidate with repository
revision `25719454a67d6b2a87942b4fb079c388e2f84086`.

The following files had identical GitHub blob identities at both revisions:

```text
attack-on-primes/FactorExtremaMonsterSemantics.lean
  f24852095b0a646c07e3478bb1393893550de991

attack-on-primes/FactorExtremaMonsterWellFounded.lean
  0f884630a8c3cbc024ad90b3ee4c5406c5f9e075

attack-on-primes/FactorExtremaMonsterConcrete.lean
  0a8ee99bd147d6b85813a22da489d60a39fe3bf6

attack-on-primes/FactorExtremaMonsterDirectRootWorkCheck.lean
  75423e303876faef50e83d97548e411995041e3b
```

Therefore the later unrelated repository activity did not mutate the submitted
direct theorem source. The immutable request remains correctly bound to its
original source commit; no new request is required merely to follow `main`.

This is a source-identity observation only. It is not elaboration evidence.

## 4. Scheduler admissibility

The private scheduler parser accepts request IDs matching:

```text
requests/[a-z0-9][a-z0-9_-]{0,95}.json
```

and requires exactly these five string fields:

```text
repository
commit
package
target
worker
```

The direct request satisfies the general route:

```text
repository = randogelist/attack-on-stokes
commit     = eef10a424e2656d351f9c9b9c12aa38f58808783
package    = attack-on-primes
target     = +FactorExtremaMonsterDirectRootWorkCheck:leanArts
worker     = leaner-e-01
```

Only request IDs beginning with `sieg-` enter the special cyclic restriction.
The Monster request does not use that prefix. The workflow assigns
`leaner-e-01` and invokes the ordinary native package builder.

Scheduler admissibility does not establish queue pickup or execution.

## 5. One-shot evidence reader audit

The pinned reader is:

```text
randogelist/test
monster-evidence/ReadDirectMonsterNative.ps1
2c11999a389d712fadf1db53fee3e2793e3ab254
```

The reader:

```text
reads only /var/lib/leaner-ci-diagnostics/slot-01/<exact-request>
checks request/source/package/target/slot/runner equality
requires FINISHED
requires exit code 0
requires all six declaration readouts
requires all nine axiom readouts
rejects sorryAx
rejects unreviewed axioms
writes a local JSON report
runs no Lean or Lake command
performs no GitHub or CI polling
starts or restarts no work
```

Its provisional allowed axiom set is:

```text
propext
Classical.choice
Quot.sound
```

The output signal

```text
MONSTER_DIRECT_PUBLIC_ROOT_NATIVE_WORK_PASS
```

means only an exact native work pass. It does not mean final certification,
database admission, binary publication, or A-Tier promotion.

## 6. Historical structural dependency evidence

The structural base has a retained request-bound native result:

```text
request = factor-extrema-structural-d69f9bb2-e07-r7
source  = d69f9bb28ccdd0e62df7b277954553ba48882259
target  = +FactorExtremaStructuralWorkCheck:leanArts
worker  = leaner-e-07
state   = FINISHED
exit    = 0
```

The reported structural capstone axioms are limited to:

```text
propext
Classical.choice
Quot.sound
```

The relevant structural files were unchanged before the direct Monster
candidate. This historical result reduces the new proof surface but does not
substitute for the current Monster request.

## 7. Remaining evidence boundary

```text
source preparation:              complete
source-invariance audit:         complete
scheduler admissibility audit:   complete
one-shot reader audit:           complete
immutable request publication:   complete
exact request readback:          complete

QUEUED:                          UNKNOWN
RUNNING:                         UNKNOWN
FINISHED:                        UNKNOWN
exit code:                       unobserved
declaration readout:             unobserved
axiom readout:                   unobserved
native work pass:                false
final certification:             false
database admission:              false
binary publication:              false
A-Tier promotion:                false
```

Missing or inaccessible native evidence remains `UNKNOWN`.
