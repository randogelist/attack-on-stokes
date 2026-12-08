# MONSTER_THEOREM — three-stage source-invariance audit

Branch: `main`  
Target: `A-Tier`  
Declaration: `MonsterTheorem.MONSTER_THEOREM`  
Native candidate: `6627cd641822ba907e3d966da47003647f5da17d`  
Observed through: `9b0b0d2c0259d04f7f0568a4330a765f80dcf54a`  
Classification: `STATIC_SOURCE_IDENTITY_NOT_NATIVE_VERIFICATION`

## Exact requests

```text
monster-theorem-algebra-6627cd64-e01-r1
  +MonsterTheorem.Core.AlgebraWorkCheck:leanArts

monster-theorem-torus-6627cd64-e01-r1
  +MonsterTheorem.Core.TorusWorkCheck:leanArts

monster-theorem-root-6627cd64-e01-r1
  +MonsterTheorem.PublicRootWorkCheck:leanArts
```

All requests are bound to:

```text
repository = randogelist/attack-on-stokes
commit     = 6627cd641822ba907e3d966da47003647f5da17d
package    = attack-on-primes
worker     = leaner-e-01
```

## Source identity

Static GitHub readback found identical blob identities at the submitted source
revision and the later observed `main` revision:

```text
MonsterTheorem/Core/Algebra.lean
  65b101b075e21e39def46a322ef122610cbc39dc

MonsterTheorem/Core/Torus.lean
  5bb4862ec3d52e7ee9c7a46d5e5f58a70165edfb

MonsterTheorem/Core.lean
  342c507304e74f322aa96368d28310cc0a9c6f6d

MonsterTheorem/Core/AlgebraWorkCheck.lean
  298d907dd830c1c867cfcf275a148a8bbe9ba10b

MonsterTheorem/Core/TorusWorkCheck.lean
  3373b4664c8abbae4c7406251a2128949a3bdbec

MonsterTheorem/PublicRootWorkCheck.lean
  475634702bd8729d7c8429c4914fd44d84792f2d
```

Therefore later audit and evidence commits did not mutate the source or any of
the three requested work-check modules. The immutable requests remain bound to
the exact source they were designed to test.

A duplicate request at the later `main` revision is not required merely to
follow documentation or unrelated project activity.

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

Those remain governed by exact request-bound native diagnostics. Missing or
inaccessible evidence remains `UNKNOWN`.
