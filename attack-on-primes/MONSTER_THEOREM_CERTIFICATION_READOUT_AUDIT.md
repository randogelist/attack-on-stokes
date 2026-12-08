# MONSTER_THEOREM — fresh certification-readout audit

Branch: `main`  
Target: `A-Tier`  
Declaration: `MonsterTheorem.MONSTER_THEOREM`  
Exact source candidate: `a46ce068ab30afec827ae4a4b3b42f4bb8390072`  
Request: `monster-theorem-cert-readout-a46ce068-e01-r1`  
Worker: `leaner-e-01`  
Classification: `STATIC_FRESH_READOUT_AUDIT_NOT_NATIVE_VERIFICATION`

## 1. Purpose

The three-stage source split isolates the mathematical dependency chain, but
its earlier decisive module name had already appeared in older requests.  The
ordinary native controller may restore a compatible target artifact with
`lake --no-build`.  Such an exit-zero cache restoration is valid build evidence,
but it need not reproduce the terminal `#check` and `#print axioms` transcript
required by this certification policy.

A fresh module was therefore added:

```text
attack-on-primes/MonsterTheorem/PublicRootCertificationWorkCheck.lean
module = MonsterTheorem.PublicRootCertificationWorkCheck
```

At the exact source candidate its GitHub blob identity is:

```text
89c68c2ae110371026133e7d20a6eff65dc6499f
```

This module name had no prior repository occurrence before publication, so an
older work-check artifact cannot satisfy the exact requested target.

## 2. Exact readout surface

The module imports only:

```lean
import MonsterTheorem.Core
```

and forces one arbitrary application of:

```lean
MonsterTheorem.MONSTER_THEOREM
```

It then emits exactly:

```lean
#check @MonsterTheorem.MONSTER_THEOREM
#print axioms MonsterTheorem.MONSTER_THEOREM
```

The axiom readout is transitive over the complete theorem proof term.  The
module does not import the expression-circuit, optimality, straight-line,
aggregate A-Tier, or factor-extrema layers.

## 3. Mathematical dependency chain

```text
MonsterTheorem.PublicRootCertificationWorkCheck
  -> MonsterTheorem.Core
      -> MonsterTheorem.Core.Torus
          -> MonsterTheorem.Core.Algebra
              -> NativeMathlib433
```

The public theorem statement and proof are unchanged.  The fresh module adds no
hypothesis, research gate, selected seed, free assembly map, root-count axiom,
circuit-complexity axiom, target-equivalent premise, or project axiom.

## 4. Exact Worker-1 binding

```text
repository = randogelist/attack-on-stokes
commit     = a46ce068ab30afec827ae4a4b3b42f4bb8390072
package    = attack-on-primes
target     = +MonsterTheorem.PublicRootCertificationWorkCheck:leanArts
worker     = leaner-e-01
request    = monster-theorem-cert-readout-a46ce068-e01-r1
```

Scheduler publication:

```text
7075aaffc6d2f52d72394ebedd3c58ab578eb349
```

The immutable five-field request was read back after publication.

## 5. Native diagnostics reader

Pinned one-shot reader:

```text
repository = randogelist/test
path       = monster-evidence/ReadMonsterTheoremCertificationReadoutNative.ps1
revision   = af7950d55cbf0d00ba9b2fe723a78b2807517eed
blob       = f7c5fac3fa8e6cc9775a633cc4ad550ea392742b
manifest   = monster-evidence/monster-theorem-certification-readout-manifest.json
```

The reader's expected record fields match the installed native-diagnostics
schema:

```text
request_id
source_repo
source_commit
package_dir
target
slot
runner_name
```

The native schema additionally stores the run ID and attempt.  The reader
selects a concrete run/attempt directory and passes those values to the local
`status` and `logs` commands rather than pretending they are part of the static
request binding.

The reader executes no Lean or Lake command, performs no GitHub or CI status
polling, and starts or restarts no work.

## 6. Acceptance policy

A scoped native work pass requires all of:

```text
exact request/source/package/target/slot/runner binding
FINISHED
exit code 0
MonsterTheorem.MONSTER_THEOREM declaration readout
MonsterTheorem.MONSTER_THEOREM transitive axiom readout
no sorryAx
no project research axiom
no unreviewed axiom
```

Provisionally reviewed foundational axioms:

```text
propext
Classical.choice
Quot.sound
```

Missing, stale, inaccessible, differently bound, truncated, or policy-exceeding
evidence remains `UNKNOWN` or requires review.  It is never inferred to pass.

## 7. Evidence boundary

This audit establishes a fresh readout module, exact request publication,
reader/schema consistency, and a fail-closed acceptance contract.  It does not
establish:

```text
scheduler pickup
native execution
Lean elaboration
FINISHED
exit code 0
declaration output
axiom output
native work pass
final certification
database admission
binary publication
A-Tier promotion
```
