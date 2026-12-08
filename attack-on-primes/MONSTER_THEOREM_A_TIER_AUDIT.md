# MONSTER_THEOREM A-Tier audit

Branch: `main`  
Primary target: `MonsterTheorem.MONSTER_THEOREM`  
Classification: `ISOLATED_PUBLIC_ROOT_SUBMITTED_UNVERIFIED`

## 1. Target identity

The primary project theorem is:

```lean
MonsterTheorem.MONSTER_THEOREM
```

It is the sharp positive-degree polynomial seed-conversion lower bound. It is
distinct from:

```lean
FactorExtrema.Monster.MONSTER_THEOREM
```

which is a separate structural factor-extrema package. Native evidence for one
declaration cannot certify the other. The identity boundary is recorded in:

```text
attack-on-primes/MONSTER_THEOREM_IDENTITY_BOUNDARY.md
```

## 2. Exact theorem contract

For `p,r : Nat`, under:

```lean
[Fact (mersenne p).Prime]
h3  : 3 <= p
hr  : 2 <= r
hrp : r <= p
```

and for:

```lean
F : (ZMod (mersenne p))[X]
hF : 0 < F.natDegree
```

such that `F` maps every depth-`(p-2)` trace seed into the depth-`(r-2)`
seed fibre, the theorem concludes:

```lean
2 ^ (p - r) <= F.natDegree
```

The selected Mersenne modulus being prime is an ordinary theorem hypothesis.
The theorem does not claim that every Mersenne number is prime.

## 3. Mathematical spine

```text
traceIter / seedSet
  -> seedSet_card_of_torus
  -> mersenne_seedSet_card
  -> degree_lower_of_full_fibre
  -> MONSTER_THEOREM
```

The torus argument establishes exact source-fibre cardinality. The polynomial
root-count bound then forces the stated degree lower bound.

## 4. Isolated theorem core

The exact theorem and its complete mathematical dependency spine now live in:

```text
attack-on-primes/MonsterTheorem/Core.lean
module = MonsterTheorem.Core
```

The later expression-circuit and sharpness consequences remain in:

```text
attack-on-primes/MonsterTheorem.lean
module = MonsterTheorem
```

That module imports `MonsterTheorem.Core`, preserving all existing declaration
names for downstream consumers. The exact public-root work check imports the
core directly. Its project chain is therefore:

```text
MonsterTheorem.PublicRootWorkCheck
  -> MonsterTheorem.Core
      -> pinned NativeMathlib433 imports
```

The preferred check no longer elaborates the circuit consequence module,
optimality layer, straight-line layer, aggregate A-Tier package, or the
factor-extrema project.

Detailed split audit:

```text
attack-on-primes/MONSTER_THEOREM_CORE_SPLIT_AUDIT.md
```

## 5. Import boundary

`MonsterTheorem.Core` imports only:

```text
Mathlib.NumberTheory.LucasLehmer
Mathlib.FieldTheory.Finite.Basic
Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
Mathlib.Tactic
```

No project research-provider module, generic factor-extrema receiver, selected
seed premise, root-count axiom, circuit-complexity axiom, free assembly map, or
theorem-equivalent premise is imported or consumed by the public theorem.

## 6. Preferred minimal work check

Exact source revision:

```text
ff8d259fe8b2bda1b374879cb27bf81635b975bb
```

Module:

```text
attack-on-primes/MonsterTheorem/PublicRootWorkCheck.lean
MonsterTheorem.PublicRootWorkCheck
```

Target:

```text
+MonsterTheorem.PublicRootWorkCheck:leanArts
```

The module forces one arbitrary application of the exact theorem and emits
only:

```lean
#check @MonsterTheorem.MONSTER_THEOREM
#print axioms MonsterTheorem.MONSTER_THEOREM
```

The root-level axiom readout is transitive over the complete theorem proof
term. Component-level readouts remain diagnostics rather than additional
requirements for this exact public-root work pass.

## 7. Worker-1 request

```text
request = monster-theorem-core-root-ff8d259f-e01-r1
source  = ff8d259fe8b2bda1b374879cb27bf81635b975bb
package = attack-on-primes
target  = +MonsterTheorem.PublicRootWorkCheck:leanArts
worker  = leaner-e-01
```

Scheduler publication:

```text
52e10f994f5372d280f42e20ef1103642b88e961
```

The exact five-field request binding was read back after publication.

The earlier request:

```text
monster-theorem-public-root-6b0a46ec-e01-r1
```

is retained as a pre-split historical request and is not required for the
current isolated candidate.

## 8. Pinned-interface and finite-field review

The high-risk finite-field proof was statically checked against the pinned
`NativeMathlib433` interfaces, including:

```text
Polynomial.natDegree_sub_C
Polynomial.natDegree_pow
Polynomial.card_le_degree_of_subset_roots
IsAlgClosed.exists_pow_nat_eq
Subfield.mem_bot_iff_pow_eq_self
mem_bot_iff_intCast
CharP.cast_eq_zero_iff
add_pow_expChar
IsPrimitiveRoot.iff_orderOf
IsPrimitiveRoot.pow_eq_one_iff_dvd
IsPrimitiveRoot.pow_inj
Nat.eq_prime_pow_of_dvd_least_prime_pow
```

No defensible theorem-level correction was identified. This is static review,
not Lean elaboration evidence.

Detailed finite-field audit:

```text
attack-on-primes/MONSTER_THEOREM_ORIGINAL_MINIMAL_AUDIT.md
```

## 9. Native evidence reader

Pinned reader:

```text
repository = randogelist/test
path       = monster-evidence/ReadMonsterTheoremCoreRootNative.ps1
revision   = f1fd7c500f6c13a0b5def113d3b2478ba058dc42
manifest   = monster-evidence/monster-theorem-core-root-manifest.json
```

It performs a single local diagnostics-store read. It does not run Lean or
Lake, poll GitHub or CI, or start or restart work.

Acceptance requires:

```text
exact request/source/package/target/slot/runner binding
FINISHED
exit code 0
MonsterTheorem.MONSTER_THEOREM declaration readout
MonsterTheorem.MONSTER_THEOREM transitive axiom readout
no sorryAx
no project research axiom
no unreviewed axiom
```

Provisionally reviewed foundational axioms:

```text
propext
Classical.choice
Quot.sound
```

## 10. Historical and supplementary packages

The verbose component work check, expression-circuit sharpness, polynomial
optimality, straight-line optimality, and aggregate A-Tier packages remain
supplementary. Their success cannot replace the exact isolated public-root
request, and their failure does not invalidate a successful exact public-root
check unless it exposes a dependency defect in `MonsterTheorem.Core`.

The factor-extrema Monster requests are independently scoped and cannot lend
promotion evidence to this theorem.

## 11. Promotion gates

`MonsterTheorem.MONSTER_THEOREM` becomes A-Tier only after all of:

1. exact request/source/package/target/slot/runner binding;
2. native `FINISHED` state;
3. exit code `0`;
4. public declaration readout;
5. complete accepted transitive axiom readout;
6. no `sorryAx`, project research axiom, or target-equivalent premise;
7. isolated import/dependency audit accepted;
8. exact passing revision frozen;
9. separate final-certification authority record.

Native exit zero alone is a work pass, not final certification, database
admission, binary publication, or A-Tier promotion.

## 12. Scope boundary

The theorem covers universal positive-degree polynomial conversion of the full
source fibre. It does not claim a lower bound for arbitrary integer algorithms,
rational or division circuits, branching algorithms, one selected input, or
modulus-specific seed search.

## 13. Current state

```text
isolated theorem core:         complete
minimal work check:            complete
Worker-1 request:              SUBMITTED
exact request readback:        complete
static finite-field audit:     complete
core split audit:              complete

QUEUED:                        UNKNOWN
RUNNING:                       UNKNOWN
FINISHED:                      UNKNOWN
exit code:                     unobserved
declaration readout:           unobserved
axiom readout:                 unobserved
native work pass:              false
final certification:           false
database admission:            false
binary publication:            false
A-Tier promotion:              false
```

Missing, stale, inaccessible, or differently bound evidence remains `UNKNOWN`.
