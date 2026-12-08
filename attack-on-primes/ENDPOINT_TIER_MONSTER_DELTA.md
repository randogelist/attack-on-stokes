# ENDPOINT TIER DELTA — MONSTER THEOREMS

This delta supersedes stale Monster-specific entries in
`ENDPOINTS_BY_TIER_CURRENT.txt` until the central register is regenerated.

## Primary project target

```text
[AN-MONSTER-001] MonsterTheorem.MONSTER_THEOREM
  Evidence: ISOLATED_PUBLIC_ROOT_SUBMITTED_UNVERIFIED
  Source: ff8d259fe8b2bda1b374879cb27bf81635b975bb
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

The exact theorem and its finite-field proof now live in:

```text
attack-on-primes/MonsterTheorem/Core.lean
module = MonsterTheorem.Core
```

The public work-check imports that core directly, excluding the later circuit,
optimality, straight-line, and aggregate A-Tier layers.

Preferred Worker-1 request:

```text
request = monster-theorem-core-root-ff8d259f-e01-r1
source  = ff8d259fe8b2bda1b374879cb27bf81635b975bb
package = attack-on-primes
target  = +MonsterTheorem.PublicRootWorkCheck:leanArts
worker  = leaner-e-01
```

The minimal work-check contains one arbitrary application, one declaration
readout, and one transitive axiom readout for the exact public theorem.

Supporting records:

```text
MONSTER_THEOREM_IDENTITY_BOUNDARY.md
MONSTER_THEOREM_CORE_SPLIT_AUDIT.md
MONSTER_THEOREM_ORIGINAL_MINIMAL_AUDIT.md
MONSTER_THEOREM_A_TIER_EVIDENCE.json
MONSTER_THEOREM_FINAL_CERTIFICATION_CANDIDATE.json
```

The pre-split request
`monster-theorem-public-root-6b0a46ec-e01-r1` remains historical and is not an
additional prerequisite for the isolated candidate.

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

It packages structural factor-extrema identities, least/greatest prime
peeling, strict multiplicative descent, a spectral bridge, and explicit
collapse. It is not a specialization or reformulation of
`MonsterTheorem.MONSTER_THEOREM`.

Its preferred request remains:

```text
request = monster-public-root-minimal-5e76ead1-e01-r1
source  = 5e76ead1b4e692ac7585edc74f349d76ac307ef4
package = attack-on-primes
target  = +FactorExtremaMonsterConcrete.PublicRootWorkCheck:leanArts
worker  = leaner-e-01
```

## Evidence non-substitution rule

```text
pass(MonsterTheorem.MONSTER_THEOREM)
  does not certify FactorExtrema.Monster.MONSTER_THEOREM

pass(FactorExtrema.Monster.MONSTER_THEOREM)
  does not certify MonsterTheorem.MONSTER_THEOREM
```

Every promotion must remain bound to the exact declaration, source revision,
module target, worker, declaration output, and transitive axiom output.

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

## Primary promotion boundary

`MonsterTheorem.MONSTER_THEOREM` remains unpromoted without all of:

```text
matching request-bound native FINISHED receipt
exit code 0
exact public declaration readout
complete reviewed transitive axiom readout
no sorryAx
no project research axiom
isolated dependency audit accepted
exact passing-revision freeze
separate final-certification authority
```

The provisionally reviewed foundational axiom set is:

```text
propext
Classical.choice
Quot.sound
```

Prepared source, request publication, static audits, or a pass of the separate
factor-extrema theorem cannot substitute for the required native evidence.

Current state for both declarations remains:

```text
native work pass:       false
final certification:    false
database admission:     false
binary publication:     false
A-Tier promotion:       false
```
