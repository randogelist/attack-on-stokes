# ENDPOINT TIER DELTA — MONSTER THEOREMS

This delta supersedes stale Monster-specific entries in
`ENDPOINTS_BY_TIER_CURRENT.txt` until the central register is regenerated.

## Primary project target

```text
[AN-MONSTER-001] MonsterTheorem.MONSTER_THEOREM
  Evidence: THREE_STAGE_PUBLIC_ROOT_SUBMITTED_UNVERIFIED
  Source: 6627cd641822ba907e3d966da47003647f5da17d
  Classification: A-TIER - NOT SURE IF
```

The theorem is the sharp positive-degree polynomial seed-conversion lower
bound:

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

## Three-stage dependency surface

```text
MonsterTheorem.PublicRootWorkCheck
  -> MonsterTheorem.Core
      -> MonsterTheorem.Core.Torus
          -> MonsterTheorem.Core.Algebra
              -> pinned NativeMathlib433
```

The stages contain:

```text
Algebra:
  trace iteration, polynomial degree growth, seed-set root counting,
  reciprocal-pair trace identity

Torus:
  algebraic-closure root construction, primitive order, Frobenius swap,
  prime-field descent, injective trace family, exact seed cardinality

Root:
  generic full-fibre degree reduction and MONSTER_THEOREM
```

The decisive target excludes the later expression-circuit, optimality,
straight-line, aggregate A-Tier, and separate factor-extrema modules.

## Exact Worker-1 requests

```text
algebra request = monster-theorem-algebra-6627cd64-e01-r1
algebra target  = +MonsterTheorem.Core.AlgebraWorkCheck:leanArts

torus request   = monster-theorem-torus-6627cd64-e01-r1
torus target    = +MonsterTheorem.Core.TorusWorkCheck:leanArts

root request    = monster-theorem-root-6627cd64-e01-r1
root target     = +MonsterTheorem.PublicRootWorkCheck:leanArts

source          = 6627cd641822ba907e3d966da47003647f5da17d
package         = attack-on-primes
worker          = leaner-e-01
```

The algebra and torus requests are diagnostics. Only the exact public-root
request is decisive for this declaration. A public-root pass already elaborates
both imported stages, so diagnostic passes are not additional promotion gates.

The minimal public-root work-check contains one arbitrary theorem application,
one declaration readout, and one complete transitive axiom readout:

```lean
#check @MonsterTheorem.MONSTER_THEOREM
#print axioms MonsterTheorem.MONSTER_THEOREM
```

Supporting records:

```text
MONSTER_THEOREM_IDENTITY_BOUNDARY.md
MONSTER_THEOREM_CORE_SPLIT_AUDIT.md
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

This distinct theorem states:

```lean
FactorExtrema.Monster.MONSTER_THEOREM
    {n : ℕ} (hn : 1 < n) :
    FactorExtrema.Monster.ConcreteMonsterPackage n
```

It is not a specialization, reformulation, or proof of
`MonsterTheorem.MONSTER_THEOREM`.

## Evidence non-substitution rule

```text
pass(MonsterTheorem.MONSTER_THEOREM)
  does not certify FactorExtrema.Monster.MONSTER_THEOREM

pass(FactorExtrema.Monster.MONSTER_THEOREM)
  does not certify MonsterTheorem.MONSTER_THEOREM
```

## Primary theorem proof spine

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

`MonsterTheorem.MONSTER_THEOREM` remains unpromoted without all of:

```text
matching request-bound native FINISHED receipt
exit code 0
exact public declaration readout
complete reviewed transitive axiom readout
no sorryAx
no project research axiom
three-stage dependency audit accepted
exact passing-revision freeze
separate final-certification authority
```

The provisionally reviewed foundational axiom set is:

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
