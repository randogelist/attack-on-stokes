# MONSTER_THEOREM — isolated-core source-invariance audit

Branch: `main`  
Target: A-Tier  
Declaration: `MonsterTheorem.MONSTER_THEOREM`  
Native candidate: `ff8d259fe8b2bda1b374879cb27bf81635b975bb`  
Observed through: `3839c5dc260de06256a151622be4406b2fca55ce`  
Classification: `STATIC_SOURCE_IDENTITY_NOT_NATIVE_VERIFICATION`

## Exact request

```text
request = monster-theorem-core-root-ff8d259f-e01-r1
package = attack-on-primes
target  = +MonsterTheorem.PublicRootWorkCheck:leanArts
worker  = leaner-e-01
```

## Source identity

Static GitHub readback found identical blob identities at the submitted source
revision and the later observed `main` revision:

```text
attack-on-primes/MonsterTheorem/Core.lean
  116da59b602fbf220aea613bcdc3db4747ea1942

attack-on-primes/MonsterTheorem/PublicRootWorkCheck.lean
  475634702bd8729d7c8429c4914fd44d84792f2d
```

Therefore later audit, evidence, and endpoint-register commits did not mutate
the theorem core or its minimal work-check. The immutable request remains bound
to the exact source it was designed to test.

A duplicate request at the later `main` revision is not required merely to
follow unrelated evidence-record changes.

The blob identifiers above are GitHub readback metadata. No separate hashing
operation was performed.

## Evidence boundary

Source identity does not establish:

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
A-Tier promotion
```

Those remain governed by the exact request-bound native diagnostics record.
Missing or inaccessible evidence remains `UNKNOWN`.
