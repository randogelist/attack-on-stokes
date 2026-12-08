# FACTOR-EXTREMA MONSTER THEOREM — CONDITIONAL SPINE

Branch: `main`  
Target: A-Tier  
Status: `PREPARED_UNVERIFIED_CONDITIONAL_CLOSURE`

This document records the first formal layer of
`FactorExtrema.Monster.MONSTER_THEOREM`. The layer is a receiver spine, not an
unconditional theorem.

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

The `ExplicitCollapseGate` statement is the terminal readout. There is no
free `assemble` field, no hidden sixth gate, and no separate target-equivalent
premise in the receiver architecture.

## Root declarations

```lean
FactorExtrema.Monster.MONSTER_THEOREM_CONDITIONAL_FORMAL_CLOSURE
```

closes from an explicit `MonsterSpine`.

```lean
FactorExtrema.Monster.MONSTER_THEOREM
```

is the typeclass-facing root. It packages the five supplied gate instances
with `MonsterSpine.ofGates` and combines them with the existing structural
factor-extrema package.

```lean
FactorExtrema.Monster.MONSTER_CONCLUSION_IFF_SPINE
```

records that, for a fixed concrete specification and `1 < n`, the conditional
conclusion is equivalent to supplying the complete five-gate spine.

## Source files

- `FactorExtremaMonsterSpine.lean`
- `FactorExtremaMonsterSpineWorkCheck.lean`

The work-check contains one explicitly labelled
`DUMMY_ARCHITECTURE_ONLY` specification. All five dummy statements are `True`.
It tests typeclass and closure wiring only. It is not evidence for any
mathematical gate.

## A-Tier boundary

This spine does **not** construct:

- a concrete intended `MonsterSpecification n`;
- `LeastPrimePeelGate`;
- `GreatestPrimePeelGate`;
- `MultiplicativeBVDescentGate`;
- `ArithmeticGeometrySpectralGate`;
- `ExplicitCollapseGate`.

Promotion requires all of the following:

1. freeze the concrete five-proposition mathematical specification;
2. verify that `explicitCollapseStatement` is the intended terminal theorem
   rather than a repackaged assumption;
3. construct all five gate inhabitants from independent source mathematics;
4. obtain a request-bound native WSL-Leaner work pass for the exact revision;
5. inspect the declaration-level axiom and dependency readout;
6. perform the separate final-certification step.

Prepared source, a dummy wiring pass, or a native work exit code alone is not
A-Tier certification.
