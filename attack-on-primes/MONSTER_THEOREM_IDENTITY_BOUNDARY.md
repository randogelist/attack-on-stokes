# MONSTER_THEOREM — identity boundary

Branch: `main`  
Target: A-Tier  
Classification: `IDENTITY_BOUNDARY_CORRECTED_PREPARED_UNVERIFIED`

## Primary theorem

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

This is the positive-degree polynomial full-fibre seed-conversion lower bound.
Its theorem-bearing source is separated into:

```text
MonsterTheorem.Core.Algebra
  -> MonsterTheorem.Core.Torus
      -> MonsterTheorem.Core
```

The preferred decisive readout is:

```text
request = monster-theorem-cert-readout-a46ce068-e01-r1
source  = a46ce068ab30afec827ae4a4b3b42f4bb8390072
package = attack-on-primes
target  = +MonsterTheorem.PublicRootCertificationWorkCheck:leanArts
worker  = leaner-e-01
```

The fresh work-check imports `MonsterTheorem.Core` directly, forces one arbitrary
application, and emits one declaration readout and one complete transitive axiom
readout. Its distinct module name prevents an older cached work-check artifact
from substituting for that transcript.

The algebra, torus, pre-fresh-readout, pre-three-stage, and pre-core-split
requests are diagnostic or historical. They are not additional prerequisites
when the exact preferred request itself passes.

## Distinct factor-extrema theorem

The repository also contains:

```lean
FactorExtrema.Monster.MONSTER_THEOREM
    {n : ℕ} (hn : 1 < n) :
    FactorExtrema.Monster.ConcreteMonsterPackage n
```

This is a different theorem. It packages structural factor-extrema identities,
least/greatest prime peeling, strict multiplicative descent, a spectral bridge,
and explicit collapse. It is not a specialization, reformulation, or proof of
`MonsterTheorem.MONSTER_THEOREM`.

Therefore:

```text
native pass of FactorExtrema.Monster.MONSTER_THEOREM
  does not certify MonsterTheorem.MONSTER_THEOREM

native pass of MonsterTheorem.MONSTER_THEOREM
  does not certify FactorExtrema.Monster.MONSTER_THEOREM
```

Evidence for either target must remain bound to the exact declaration, source
revision, module target, assigned worker, declaration output, and transitive
axiom output.

## Promotion boundary

The primary theorem is not A-Tier until the exact preferred request has a
matching native `FINISHED` record with exit code `0`, the declaration and
transitive axiom readouts are present and accepted, no `sorryAx` or project
research axiom appears, the dependency audit is accepted, the passing revision
is frozen, and a separate final-certification record is issued.

Prepared source, request publication, static inspection, diagnostic-layer
passes, or a pass of the factor-extrema theorem cannot substitute for that
evidence.
