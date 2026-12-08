# Original MONSTER_THEOREM — source-invariance audit

Branch: `main`  
Target: A-Tier  
Declaration: `MonsterTheorem.MONSTER_THEOREM`  
Native candidate: `6b0a46eca1b6f3baf2270be273f8f852c15ffa80`  
Observed through: `570801399ad1918c98a5cb165392308e13fb83fa`  
Classification: `STATIC_SOURCE_IDENTITY_NOT_NATIVE_VERIFICATION`

## Exact request

```text
request = monster-theorem-public-root-6b0a46ec-e01-r1
package = attack-on-primes
target  = +MonsterTheorem.PublicRootWorkCheck:leanArts
worker  = leaner-e-01
```

## Source identity

Static GitHub readback found identical blob identities at the submitted source
revision and the later observed `main` revision:

```text
attack-on-primes/MonsterTheorem.lean
  e45845468ebe8b7bc2bc9b130b0104a977b88647

attack-on-primes/MonsterTheorem/PublicRootWorkCheck.lean
  6a8ab3f02ae87d9ec30e213c79c0b01691d6a98a
```

Therefore later audit, evidence, and unrelated project commits did not mutate
the theorem or its minimal work-check. The immutable request remains correctly
bound to the source it was designed to test.

A duplicate request at the later `main` revision is not required merely to
follow unrelated repository activity.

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
