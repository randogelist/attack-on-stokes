# FACTOR-EXTREMA MONSTER THEOREM — RECEIVER SPINE

Branch: `main`  
Target: A-Tier  
Status: `GENERIC_RECEIVER_RETAINED_STRENGTHENED_CONCRETE_ROOT_SUBMITTED`

This document records the reusable five-gate receiver architecture. The
receiver is not the public `MONSTER_THEOREM` declaration: the generic entry
point is

```lean
FactorExtrema.Monster.MONSTER_THEOREM_FROM_GATES
```

while the unconditional concrete specialization is

```lean
FactorExtrema.Monster.MONSTER_THEOREM
```

in `FactorExtremaMonsterConcrete.lean`.

## Dependency shape

```text
FactorExtrema.STRUCTURAL_FACTOR_EXTREMA hn
                      |
                      v
        StructuralFactorPackage n

MonsterSpecification n
  |-- leastPrimePeelStatement
  |-- greatestPrimePeelStatement
  |-- multiplicativeBVDescentStatement
  |-- arithmeticGeometrySpectralStatement
  `-- explicitCollapseStatement

five gate instances
  |-- LeastPrimePeelGate
  |-- GreatestPrimePeelGate
  |-- MultiplicativeBVDescentGate
  |-- ArithmeticGeometrySpectralGate
  `-- ExplicitCollapseGate
                      |
                      v
                 MonsterSpine
                      |
                      v
              MonsterConclusion
```

`MonsterConclusion spec` contains:

1. the existing `StructuralFactorPackage n`;
2. the exact five-proof `MonsterSpine spec`.

The `ExplicitCollapseGate` statement is the terminal readout. There is no free
`assemble` field, hidden sixth gate, or separate target-equivalent premise in
the receiver architecture.

## Generic declarations

```lean
FactorExtrema.Monster.MONSTER_THEOREM_CONDITIONAL_FORMAL_CLOSURE
```

closes from an explicit `MonsterSpine`.

```lean
FactorExtrema.Monster.MONSTER_THEOREM_FROM_GATES
```

packages five supplied gate instances with `MonsterSpine.ofGates` and combines
them with the existing structural factor-extrema package.

```lean
FactorExtrema.Monster.MONSTER_CONCLUSION_IFF_SPINE
```

records that, for a fixed specification and `1 < n`, the conditional conclusion
is equivalent to supplying the complete five-gate spine.

## Concrete promotion

The exact concrete contract, semantic objects, and unconditional proofs are in:

```text
FactorExtremaMonsterSemantics.lean
FactorExtremaMonsterConcrete.lean
FactorExtremaMonsterConcreteWorkCheck.lean
```

The public theorem

```lean
FactorExtrema.Monster.MONSTER_THEOREM
```

returns `ConcreteMonsterPackage n` from the sole hypothesis `1 < n`.
`MONSTER_THEOREM_CONCRETE` is a compatibility alias.

The strengthened concrete contract freezes:

```text
least-prime one-step peel plus a complete least-prime-first residual path;
greatest-prime one-step peel plus the dual complete residual path;
explicit divisor-valued suffix-product chains;
exact discrete variation = Omega(n) in both directions;
tropical atom/coatom multiplication laws;
a Mellin/Gibbs/moment-entropy spectral bridge;
an explicit collapse coordinate map (minFac,maxPrimeFactor,Omega);
prime-power and rank-two collapse criteria.
```

Every residual in either path divides the source integer. Both paths begin at
`n`, contain `Omega(n)+1` residuals, use the same prime-factor multiset, and are
ordered in opposite directions.

## Architecture-only work check

`FactorExtremaMonsterSpineWorkCheck.lean` retains one explicitly labelled
`DUMMY_ARCHITECTURE_ONLY` specification. All five dummy statements are `True`.
It tests only the generic receiver wiring and must never be treated as evidence
for the concrete theorem.

The concrete work check contains no dummy instances and targets the public root
directly.

## Evidence boundary

The current strengthened public-root native candidate is:

```text
source  = fc795a09c30b05a5c560f8a81a29979d8d9832d7
request = monster-bv-semantics-fc795a09-e01-r1
worker  = leaner-e-01
target  = +FactorExtremaMonsterConcreteWorkCheck:leanArts
```

Scheduler publication:

```text
c4ab103438d0f0cde3f487580f0628bf946d0453
```

Source preparation and request publication do not establish native success.
Promotion still requires the exact request-bound `FINISHED` receipt, exit code
`0`, declaration and axiom readouts, semantic/dependency acceptance, and a
separate final-certification record.
