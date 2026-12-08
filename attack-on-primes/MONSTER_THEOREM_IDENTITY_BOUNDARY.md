# MONSTER_THEOREM — identity boundary

Branch: `main`  
Target: A-Tier  
Classification: `IDENTITY_BOUNDARY_CORRECTED_PREPARED_UNVERIFIED`

## Primary theorem

The project theorem originally named `MONSTER_THEOREM` is:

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

It is the positive-degree polynomial seed-conversion lower bound. Its proof
proceeds through exact finite-field seed cardinality and a polynomial root-count
argument.

The theorem-bearing source is separated into:

```text
MonsterTheorem.Core.Algebra
  -> MonsterTheorem.Core.Torus
      -> MonsterTheorem.Core
```

The decisive work-check imports `MonsterTheorem.Core` directly. Later
expression-circuit, optimality, straight-line, and aggregate A-Tier layers are
not dependencies of that work-check.

The preferred native request is:

```text
request = monster-theorem-root-6627cd64-e01-r1
source  = 6627cd641822ba907e3d966da47003647f5da17d
package = attack-on-primes
target  = +MonsterTheorem.PublicRootWorkCheck:leanArts
worker  = leaner-e-01
```

The work-check contains one arbitrary application of the exact theorem, one
`#check`, and one complete transitive `#print axioms` command.

The separate algebra and torus requests are diagnostics only:

```text
monster-theorem-algebra-6627cd64-e01-r1
monster-theorem-torus-6627cd64-e01-r1
```

They localize a failure but are not additional prerequisites if the exact public
root itself passes.

Historical requests bound to pre-three-stage source revisions are not
additional certification prerequisites.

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

The two targets may be promoted independently, but evidence must remain bound
to the exact declaration, source revision, target, worker, declaration output,
and transitive axiom output.

## Promotion boundary

The primary theorem is not A-Tier until the exact preferred request has a
matching native `FINISHED` record with exit code `0`, the declaration and
transitive axiom readouts are present and accepted, no `sorryAx` or project
research axiom appears, the three-stage dependency audit is accepted, the
passing revision is frozen, and a separate final-certification record is
issued.

Prepared source, request publication, static inspection, diagnostic-layer
passes, or a pass of the factor-extrema theorem cannot substitute for that
evidence.
