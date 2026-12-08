# FACTOR-EXTREMA MONSTER — EXACT CANONICAL PATH AUDIT

Target: `FactorExtrema.Monster.MONSTER_THEOREM_EXACT_CANONICAL_UNIVERSAL_ROOT`  
Pointwise root: `FactorExtrema.Monster.MONSTER_THEOREM_EXACT_CANONICAL_NORMAL_FORM`  
Exact candidate source: `80f29c51475696e00db7c51cbe6868639db76d0b`  
Classification: `STATIC_AUDIT_NOT_NATIVE_CERTIFICATION`

## 1. Extensional closure

The preceding canonical layer proves that monotone peel paths have identical
factor and residual data. The exact layer proves:

```lean
peelPath_eq_of_data_eq
wellFoundedPeelPath_eq_of_path_eq
```

Every remaining field of `PeelPath` after `factors` and `residuals` is a proof.
Every remaining field of `WellFoundedPeelPath` after `path` is also a proof.
Lean proof irrelevance therefore upgrades data equality to equality of the
complete structures.

This yields:

```lean
sortedLE_peelPath_unique
sortedGE_peelPath_unique
sortedLE_wellFoundedPeelPath_unique
sortedGE_wellFoundedPeelPath_unique
```

## 2. Exact normal form

`ExactCanonicalMonsterNormalForm n` contains the canonical normal form and
proves that every ascending-sorted path is equal to its selected least path,
every descending-sorted path is equal to its selected greatest path, and the
same equalities hold for complete well-founded path certificates.

The pointwise theorem is:

```lean
MONSTER_THEOREM_EXACT_CANONICAL_NORMAL_FORM
    {n : Nat} (hn : 1 < n) :
    ExactCanonicalMonsterNormalForm n
```

The zero-input universal root is:

```lean
MONSTER_THEOREM_EXACT_CANONICAL_UNIVERSAL_ROOT :
    UniversalExactCanonicalMonsterTheory
```

Exact object uniqueness adds no premise, as recorded by:

```lean
EXACT_CANONICAL_MONSTER_NORMAL_FORM_IFF_CANONICAL
UNIVERSAL_EXACT_CANONICAL_MONSTER_IFF_CANONICAL
```

## 3. Dependency boundary

The project import chain is:

```text
FactorExtremaMonsterCanonicalExact
  -> FactorExtremaMonsterCanonical
      -> FactorExtremaMonsterUniversal
          -> FactorExtremaMonsterConcrete
              -> FactorExtremaMonsterWellFounded
                  -> FactorExtremaMonsterSemantics
                      -> FactorExtremaStructural
```

The chain remains receiver-free. It imports no generic Monster specification,
gate typeclass, dummy instance, or target-equivalent premise.

## 4. Static source audit

The exact source and work-check files contain no `sorry`, `admit`, `unsafe`, or
explicit `axiom` declaration. The work check requests declaration and axiom
readouts for every extensionality, uniqueness, pointwise-root, and universal-
root theorem.

Static inspection does not establish elaboration or accepted transitive axiom
closure.

## 5. Worker-1 request

```text
request = monster-exact-canonical-80f29c51-e01-r1
source  = 80f29c51475696e00db7c51cbe6868639db76d0b
package = attack-on-primes
target  = +FactorExtremaMonsterCanonicalExactWorkCheck:leanArts
worker  = leaner-e-01
```

Scheduler publication:

```text
4c2e70606423703955b5882e65e35580c8c996be
```

## 6. Certification boundary

Promotion still requires the exact matching native `FINISHED` receipt, exit
code `0`, all declaration readouts, complete accepted axiom readouts, no
`sorryAx`, no project research axiom, exact passing-revision freeze, and a
separate final-certification authority record. A work pass is not database
admission or binary publication.
