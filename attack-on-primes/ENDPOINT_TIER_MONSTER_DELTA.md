# ENDPOINT TIER DELTA — MONSTER THEOREMS

This delta supersedes stale Monster-specific entries in
`ENDPOINTS_BY_TIER_CURRENT.txt` until the central register is regenerated.

## Primary project target

```text
[AN-MONSTER-001] MonsterTheorem.MONSTER_THEOREM
  Evidence: FRESH_CERTIFICATION_READOUT_SUBMITTED_UNVERIFIED
  Source: a46ce068ab30afec827ae4a4b3b42f4bb8390072
  Classification: A-TIER - NOT SURE IF
```

The theorem is:

```lean
MonsterTheorem.MONSTER_THEOREM
    {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p)
    (F : (ZMod (mersenne p))[X])
    (hF : 0 < F.natDegree)
    (hmap : ∀ x : ZMod (mersenne p),
      traceIter x (p - 2) = 0 →
      traceIter (F.eval x) (r - 2) = 0) :
    2 ^ (p - r) ≤ F.natDegree
```

## Exact dependency surface

```text
MonsterTheorem.PublicRootCertificationWorkCheck
  -> MonsterTheorem.Core
      -> MonsterTheorem.Core.Torus
          -> MonsterTheorem.Core.Algebra
              -> pinned NativeMathlib433
```

The decisive target excludes the later expression-circuit, optimality,
straight-line, aggregate A-Tier, and separate factor-extrema modules.

## Preferred Worker-1 request

```text
request = monster-theorem-cert-readout-a46ce068-e01-r1
source  = a46ce068ab30afec827ae4a4b3b42f4bb8390072
package = attack-on-primes
target  = +MonsterTheorem.PublicRootCertificationWorkCheck:leanArts
worker  = leaner-e-01
```

The work-check has a fresh module name, so an older cached work-check artifact
cannot substitute for the requested compiler transcript. It forces one
arbitrary application and emits exactly:

```lean
#check @MonsterTheorem.MONSTER_THEOREM
#print axioms MonsterTheorem.MONSTER_THEOREM
```

The earlier three-stage requests remain diagnostic or historical:

```text
monster-theorem-algebra-6627cd64-e01-r1
monster-theorem-torus-6627cd64-e01-r1
monster-theorem-root-6627cd64-e01-r1
```

They are not additional requirements when the exact preferred request itself
passes.

Supporting records:

```text
MONSTER_THEOREM_IDENTITY_BOUNDARY.md
MONSTER_THEOREM_CORE_SPLIT_AUDIT.md
MONSTER_THEOREM_CERTIFICATION_READOUT_AUDIT.md
MONSTER_THEOREM_ORIGINAL_MINIMAL_AUDIT.md
MONSTER_THEOREM_A_TIER_EVIDENCE.json
MONSTER_THEOREM_FINAL_CERTIFICATION_CANDIDATE.json
```

## Separate factor-extrema theorem

```text
[AN-FACTOR-MONSTER-001] FactorExtrema.Monster.MONSTER_THEOREM
  Evidence: MINIMAL_PUBLIC_ROOT_WORKCHECK_SUBMITTED_UNVERIFIED
  Source: 5e76ead1b4e692ac7585edc74f349d76ac307ef4
  Classification: A-TIER - NOT SURE IF
```

This is not a specialization, reformulation, or proof of
`MonsterTheorem.MONSTER_THEOREM`. Evidence is not interchangeable.

## Primary proof spine

```text
traceIter / seedSet
  -> seedSet_card_of_torus
  -> mersenne_seedSet_card
  -> degree_lower_of_full_fibre
  -> MonsterTheorem.MONSTER_THEOREM
```

The theorem covers universal positive-degree polynomial full-fibre conversion.
It does not claim a lower bound for arbitrary integer algorithms, division or
rational circuits, branching algorithms, one selected seed, or modulus-specific
search.

## Promotion boundary

The primary theorem remains unpromoted without all of:

```text
matching request-bound native FINISHED receipt
exit code 0
exact public declaration readout
complete reviewed transitive axiom readout
no sorryAx
no project research axiom
dependency audit accepted
exact passing-revision freeze
separate final-certification authority
```

Provisionally reviewed foundational axioms:

```text
propext
Classical.choice
Quot.sound
```

Current state:

```text
native work pass:       false
final certification:    false
database admission:     false
binary publication:     false
A-Tier promotion:       false
```
