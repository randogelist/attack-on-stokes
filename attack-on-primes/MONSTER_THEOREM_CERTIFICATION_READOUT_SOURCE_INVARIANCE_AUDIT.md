# MONSTER_THEOREM — certification-readout source invariance

Branch: `main`  
Target: `A-Tier`  
Declaration: `MonsterTheorem.MONSTER_THEOREM`  
Native candidate: `a46ce068ab30afec827ae4a4b3b42f4bb8390072`  
Observed through: `d988f42a275c5e004747bc18e9e158adba9dc664`  
Classification: `STATIC_SOURCE_IDENTITY_NOT_NATIVE_VERIFICATION`

## Exact request

```text
request = monster-theorem-cert-readout-a46ce068-e01-r1
package = attack-on-primes
target  = +MonsterTheorem.PublicRootCertificationWorkCheck:leanArts
worker  = leaner-e-01
```

## Source identity

Static GitHub readback retained these exact blob identities from the submitted
revision through the later observed `main` revision:

```text
MonsterTheorem/Core/Algebra.lean
  65b101b075e21e39def46a322ef122610cbc39dc

MonsterTheorem/Core/Torus.lean
  5bb4862ec3d52e7ee9c7a46d5e5f58a70165edfb

MonsterTheorem/Core.lean
  342c507304e74f322aa96368d28310cc0a9c6f6d

MonsterTheorem/PublicRootCertificationWorkCheck.lean
  89c68c2ae110371026133e7d20a6eff65dc6499f
```

Therefore the subsequent audit, evidence-ledger, endpoint-register, and identity
boundary commits did not mutate the theorem core or fresh work-check. The
immutable request remains bound to the exact source it was designed to test.

A duplicate request is not required merely because documentation or unrelated
project work advances `main`.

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
