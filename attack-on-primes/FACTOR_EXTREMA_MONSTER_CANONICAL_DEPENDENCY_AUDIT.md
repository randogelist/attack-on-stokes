# FACTOR-EXTREMA MONSTER — CANONICAL NORMAL-FORM AUDIT

Target: `FactorExtrema.Monster.MONSTER_THEOREM_CANONICAL_UNIVERSAL_ROOT`  
Pointwise root: `FactorExtrema.Monster.MONSTER_THEOREM_CANONICAL_NORMAL_FORM`  
Exact candidate source: `e4089a3cbdbd065391ddee25ab87203d80381da4`  
Classification: `STATIC_DEPENDENCY_AUDIT_NOT_NATIVE_CERTIFICATION`

## 1. Receiver-free import chain

The exact project chain begins:

```text
FactorExtremaMonsterCanonical
  -> FactorExtremaMonsterUniversal
      -> FactorExtremaMonsterConcrete
          -> FactorExtremaMonsterWellFounded
              -> FactorExtremaMonsterSemantics
                  -> FactorExtremaStructural
```

None of these modules imports `FactorExtremaMonsterSpine`. The canonical root
therefore consumes no `MonsterSpecification`, gate typeclass, generic receiver,
dummy specification, or theorem-equivalent assembly premise.

## 2. Canonicality theorem

For any list `factors` of primes whose product is `n`, the source proves:

```lean
List.Perm factors (Stripping.ascendingFactors n)
List.Perm factors (Stripping.descendingFactors n)
```

If the list is nondecreasing, it is exactly the ascending canonical list. If it
is nonincreasing, it is exactly the descending canonical list:

```lean
sortedPrimeFactorization_eq_ascending
sortedPrimeFactorization_eq_descending
```

For `PeelPath n`, this determines both data fields:

```text
factors
residuals = suffixProducts factors
```

Consequently two ascending-sorted paths have identical factor and residual
data, and the same holds for two descending-sorted paths.

## 3. Pinned API signatures

The package uses `NativeMathlib433`, pinned to:

```text
Lean:    leanprover/lean4:v4.33.0
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d
```

The relevant pinned APIs are:

```lean
Nat.primeFactorsList_unique
    (hprod : factors.prod = n)
    (hprime : forall p in factors, p.Prime) :
    List.Perm factors n.primeFactorsList

List.Perm.eq_of_sortedLE
    (hleft : left.SortedLE)
    (hright : right.SortedLE) :
    List.Perm left right -> left = right

List.Perm.eq_of_sortedGE
    (hleft : left.SortedGE)
    (hright : right.SortedGE) :
    List.Perm left right -> left = right
```

The descending permutation is obtained by composing uniqueness of the prime
factor multiset with `Stripping.descendingFactors_perm_ascending`.

## 4. Canonical Monster normal form

`CanonicalMonsterNormalForm n` contains:

```text
ConcreteMonsterCertificate n
canonical least well-founded path
canonical greatest well-founded path
exact ascending/descending factor lists
exact suffix-product residual lists
uniqueness of all sorted alternative path data
```

The builder

```lean
canonicalMonsterNormalForm_of_certificate
```

uses only an ordinary concrete certificate and `1 < n`. Therefore:

```lean
CANONICAL_MONSTER_NORMAL_FORM_IFF_CERTIFICATE
```

shows that canonicality adds no new mathematical assumption at a nontrivial
integer.

The zero-input universal theorem is:

```lean
MONSTER_THEOREM_CANONICAL_UNIVERSAL_ROOT :
  UniversalCanonicalMonsterTheory
```

and the universal equivalence is:

```lean
UNIVERSAL_CANONICAL_MONSTER_IFF_CERTIFICATE
```

## 5. Static proof-surface audit

The canonical source and its work check contain no `sorry`, `admit`, `unsafe`,
or explicit `axiom` declaration. The work check requests declaration and axiom
readouts for every permutation, sorted-uniqueness, path-uniqueness, pointwise
normal-form, and universal-root theorem.

Static inspection does not establish elaboration, compiled dependency closure,
or an accepted axiom result.

## 6. Worker-1 request

```text
request = monster-canonical-e4089a3c-e01-r1
source  = e4089a3cbdbd065391ddee25ab87203d80381da4
package = attack-on-primes
target  = +FactorExtremaMonsterCanonicalWorkCheck:leanArts
worker  = leaner-e-01
```

Scheduler publication:

```text
e7358f1f48cd00e5758048087873fcb0d4a3b869
```

## 7. Remaining certification boundary

Promotion requires all of:

1. exact request/source/package/target/worker binding;
2. native `FINISHED` state;
3. native exit code `0`;
4. all required declaration readouts;
5. complete accepted `#print axioms` output;
6. no `sorryAx` or project research axiom;
7. semantic and dependency audit acceptance;
8. exact passing-revision freeze;
9. separate final-certification authority record;
10. database admission and publication only through their own evidence paths.

Missing, stale, differently bound, or inaccessible observations remain
`UNKNOWN`. Native exit zero alone is a work pass, not final certification.
