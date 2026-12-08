# MONSTER_THEOREM A-Tier audit

Branch: `main`  
Primary target: `MonsterTheorem.MONSTER_THEOREM`  
Classification: `THREE_STAGE_PUBLIC_ROOT_SUBMITTED_UNVERIFIED`

## 1. Target identity

The primary project theorem is:

```lean
MonsterTheorem.MONSTER_THEOREM
```

It is the positive-degree polynomial seed-conversion lower bound. It is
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

## 4. Three-stage theorem core

The exact project dependency chain is now:

```text
MonsterTheorem.PublicRootWorkCheck
  -> MonsterTheorem.Core
      -> MonsterTheorem.Core.Torus
          -> MonsterTheorem.Core.Algebra
              -> pinned NativeMathlib433 imports
```

### Algebra stage

```text
attack-on-primes/MonsterTheorem/Core/Algebra.lean
```

This contains trace iteration, polynomial degree growth, seed-set root counting,
and the reciprocal-pair trace identity.

### Torus stage

```text
attack-on-primes/MonsterTheorem/Core/Torus.lean
```

This contains the algebraic-closure root construction, primitive-order proof,
Frobenius swap, prime-field descent, injective trace family, and exact Mersenne
seed cardinality.

### Final root stage

```text
attack-on-primes/MonsterTheorem/Core.lean
```

This contains only:

```text
degree_lower_of_full_fibre
MONSTER_THEOREM
```

The later expression-circuit and sharpness consequences remain in
`attack-on-primes/MonsterTheorem.lean`, which imports the core and preserves all
existing downstream declaration names.

Detailed split audit:

```text
attack-on-primes/MONSTER_THEOREM_CORE_SPLIT_AUDIT.md
```

## 5. Import boundary

The direct Mathlib imports are:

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

## 6. Exact source revision and work checks

Exact source revision:

```text
6627cd641822ba907e3d966da47003647f5da17d
```

Diagnostic algebra target:

```text
+MonsterTheorem.Core.AlgebraWorkCheck:leanArts
```

Diagnostic torus target:

```text
+MonsterTheorem.Core.TorusWorkCheck:leanArts
```

Decisive public-root target:

```text
+MonsterTheorem.PublicRootWorkCheck:leanArts
```

The public-root module forces one arbitrary application of the exact theorem and
emits only:

```lean
#check @MonsterTheorem.MONSTER_THEOREM
#print axioms MonsterTheorem.MONSTER_THEOREM
```

The root-level axiom readout is transitive over the complete theorem proof term.
The diagnostic requests localize failures but are not additional prerequisites
if the public-root target itself passes.

## 7. Exact Worker-1 requests

```text
algebra request = monster-theorem-algebra-6627cd64-e01-r1
torus request   = monster-theorem-torus-6627cd64-e01-r1
root request    = monster-theorem-root-6627cd64-e01-r1
source          = 6627cd641822ba907e3d966da47003647f5da17d
package         = attack-on-primes
worker          = leaner-e-01
```

Scheduler publication containing all three exact bindings:

```text
acf7a0c54b01d991ae8219460eaa736ff795e099
```

The exact five-field bindings were read back after publication.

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
path       = monster-evidence/ReadMonsterTheoremThreeStageNative.ps1
revision   = 20599acec660ad00e80e2adc301af4eeeff8128f
manifest   = monster-evidence/monster-theorem-three-stage-manifest.json
```

It performs one local diagnostics-store read for each exact request. It does not
run Lean or Lake, poll GitHub or CI, or start or restart work.

For each layer it requires:

```text
exact request/source/package/target/slot/runner binding
FINISHED
exit code 0
required declaration readouts
required transitive axiom readouts
no sorryAx
no project research axiom
no unreviewed axiom
```

The public-root result alone controls the public-root work-pass signal.
Provisionally reviewed foundational axioms:

```text
propext
Classical.choice
Quot.sound
```

## 10. Historical and supplementary packages

Pre-three-stage requests, verbose component checks, expression-circuit
sharpness, polynomial optimality, straight-line optimality, and aggregate
A-Tier packages remain historical or supplementary. Their success cannot
replace the exact current public-root request.

The factor-extrema Monster requests are independently scoped and cannot lend
promotion evidence to this theorem.

## 11. Promotion gates

`MonsterTheorem.MONSTER_THEOREM` becomes A-Tier only after all of:

1. exact public-root request/source/package/target/slot/runner binding;
2. native `FINISHED` state;
3. exit code `0`;
4. public declaration readout;
5. complete accepted transitive axiom readout;
6. no `sorryAx`, project research axiom, or target-equivalent premise;
7. three-stage import/dependency audit accepted;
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
three-stage theorem core:      complete
algebra diagnostic target:     complete
torus diagnostic target:       complete
minimal public-root target:    complete
Worker-1 requests:             SUBMITTED
exact request readbacks:       complete
static finite-field audit:     complete
three-stage split audit:       complete
one-shot native reader:        complete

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
