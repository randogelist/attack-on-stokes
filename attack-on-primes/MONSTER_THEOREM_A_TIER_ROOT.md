# MONSTER_THEOREM — FINAL A-TIER SOURCE ROOT

Branch: `main`  
Target: `MonsterTheorem.ATier.MONSTER_THEOREM_A_TIER_ROOT`  
Status: `FINAL_SOURCE_ROOT_SUBMITTED_UNVERIFIED`

## 1. Exact source binding

The final review target is frozen at:

```text
16304b2c9ffc283a89dfb65761df4d5a3c6b3043
```

Files:

```text
attack-on-primes/MonsterTheoremATierRoot.lean
attack-on-primes/MonsterTheoremATierRootWorkCheck.lean
```

Lake target:

```text
+MonsterTheoremATierRootWorkCheck:leanArts
```

## 2. Final theorem package

For `p,r : Nat`, under the ordinary hypotheses

```lean
[Fact (mersenne p).Prime]
h3  : 3 <= p
hr  : 2 <= r
hrp : r <= p
```

the root returns:

```lean
MonsterTheorem.ATier.MonsterATierPackage p r
```

The package contains five proved components.

### Exact source-fibre cardinality

```text
card S_(p-2) = 2^(p-2)
```

### Exact target-fibre cardinality

```text
card S_(r-2) = 2^(r-2)
```

### Exact polynomial-degree optimality

Every positive-degree polynomial converter correct on the complete source
fibre has degree at least

```text
2^(p-r),
```

and the canonical trace converter `T_(p-r)(X)` has exactly that degree.

### Exact expression-circuit depth optimality

Every correct division-free expression circuit has multiplication depth at
least

```text
p-r,
```

and the repeated-squaring trace circuit attains that depth.

### Exact shared straight-line multiplication-count optimality

Every correct register-based straight-line converter has at least

```text
p-r
```

multiplication instructions, and the reused-register trace program attains
that count exactly.

## 3. Direct dependency roots

The final package is assembled only from:

```text
MonsterTheorem.mersenne_seedSet_card
MonsterTheorem.Optimality.MONSTER_THEOREM_POLYNOMIAL_OPTIMALITY
MonsterTheorem.MONSTER_THEOREM_SHARP
MonsterTheorem.StraightLine.MONSTER_THEOREM_STRAIGHT_LINE_OPTIMALITY
```

It does not consume:

```text
FactorExtrema.Monster.MONSTER_THEOREM
any project research gate
any free assembly map
any selected-seed-only premise
any target-equivalent premise
```

The prime-Mersenne condition remains an explicit ordinary theorem hypothesis;
no claim that all Mersenne numbers are prime is made.

## 4. Scope boundary

Covered models:

```text
- universal positive-degree polynomial conversion;
- division-free expression circuits;
- register-based shared straight-line programs;
- correctness on the complete source seed fibre.
```

Excluded models:

```text
- arbitrary integer algorithms;
- division or rational-function circuits;
- branching algorithms;
- one selected seed;
- modulus-specific seed search.
```

The separate rigidity theorem remains an extension and is not required for the
base A-Tier root.

## 5. Worker-1 submission

Immutable request:

```text
monster-a-tier-root-16304b2c-e01-r1
```

Scheduler publication:

```text
4aaf76ca7c072f1fee6e76a22d82bca9cc7f75c1
```

Binding:

```text
repository = randogelist/attack-on-stokes
commit     = 16304b2c9ffc283a89dfb65761df4d5a3c6b3043
package    = attack-on-primes
target     = +MonsterTheoremATierRootWorkCheck:leanArts
worker     = leaner-e-01
```

## 6. Required native readout

The work-check requests declaration and axiom readouts for all five component
proofs and the final root:

```text
sourceSeedCardinality_proof
targetSeedCardinality_proof
polynomialOptimality_proof
expressionDepthOptimality_proof
straightLineOptimality_proof
MONSTER_THEOREM_A_TIER_ROOT
```

The machine-readable fail-closed record is:

```text
attack-on-primes/MONSTER_THEOREM_A_TIER_ROOT_EVIDENCE.json
```

## 7. Remaining promotion gates

The following are still required:

1. matching request-bound native `FINISHED` receipt;
2. exit code `0`;
3. expected declaration output;
4. acceptable `#print axioms` output;
5. absence of `sorryAx` and project research axioms;
6. accepted import/dependency audit;
7. exact passing revision freeze;
8. separate final certification.

A native work pass is not database admission or binary publication. Missing,
stale, or unbound evidence remains `UNKNOWN` and cannot be promoted.

## 8. Dependency and premise audit

The static source-level audit is recorded in:

```text
attack-on-primes/MONSTER_THEOREM_DEPENDENCY_AUDIT.md
```

It freezes the exact project import chain:

```text
MonsterTheoremATierRoot
    -> MonsterTheoremStraightLine
        -> MonsterTheoremOptimality
            -> MonsterTheorem
                -> five named Mathlib imports
```

It separately records the ordinary theorem premises, converter membership and
correctness fields, canonical witnesses, local `NativeMathlib433` foundation,
and the distinction between registered Lake targets and the actual import
closure. The audit is static and does not replace native import or axiom
evidence.

## 9. Final-certification candidate

The fail-closed final-certification template is:

```text
attack-on-primes/MONSTER_THEOREM_FINAL_CERTIFICATION_CANDIDATE.json
```

It is bound to the exact source revision and worker-1 request above. All native
observation, axiom acceptance, final-certification, database-admission, binary-
publication, and A-Tier fields remain false, `null`, or `UNKNOWN` until matching
evidence is inserted.

The candidate explicitly records that native exit code `0` alone is only a work
pass and cannot establish final certification.
