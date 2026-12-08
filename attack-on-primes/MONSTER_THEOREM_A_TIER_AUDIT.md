# MONSTER_THEOREM A-Tier audit

Branch: `main`  
Primary target: `MonsterTheorem.MONSTER_THEOREM`  
Classification: `ORIGINAL_MONSTER_THEOREM_MINIMAL_ROOT_SUBMITTED_UNVERIFIED`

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
declaration cannot certify the other. The exact identity boundary is recorded
in:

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

such that `F` maps every depth-`p` trace seed into the depth-`r` seed fibre,
the theorem concludes:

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

The source also derives circuit-depth and sharpness consequences, but those are
supplementary to certification of the exact public declaration.

## 4. Import boundary

`MonsterTheorem.lean` imports only:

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

## 5. Preferred minimal work check

Exact source revision:

```text
6b0a46eca1b6f3baf2270be273f8f852c15ffa80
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

## 6. Worker-1 request

```text
request = monster-theorem-public-root-6b0a46ec-e01-r1
source  = 6b0a46eca1b6f3baf2270be273f8f852c15ffa80
package = attack-on-primes
target  = +MonsterTheorem.PublicRootWorkCheck:leanArts
worker  = leaner-e-01
```

Scheduler publication:

```text
dd48500c595be938699b7cb004e2891a40c86f9a
```

The exact five-field request binding was read back after publication.

## 7. Pinned-interface and finite-field review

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

No defensible source correction was found. This is static review, not Lean
elaboration evidence.

Detailed audit:

```text
attack-on-primes/MONSTER_THEOREM_ORIGINAL_MINIMAL_AUDIT.md
```

## 8. Native evidence reader

Pinned reader:

```text
repository = randogelist/test
path       = monster-evidence/ReadOriginalMonsterTheoremNative.ps1
revision   = b7efdf031dd2f927105921ba70e2ef730861ea7a
manifest   = monster-evidence/original-monster-theorem-manifest.json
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

## 9. Historical and supplementary requests

The earlier request:

```text
monster-theorem-workcheck-59847a1e-e01-r1
+MonsterTheoremWorkCheck:leanArts
```

checks a verbose component-level transcript for the same unchanged theorem
source. It is retained as diagnostic evidence but is not required for the
minimal public-root work pass.

The strict, optimality, straight-line, and aggregate A-Tier packages remain
supplementary strengthening layers. Their success cannot replace the exact
public-root request, and their failure does not invalidate a successful exact
public-root check unless it exposes a dependency defect in the public theorem.

The factor-extrema Monster requests are independently scoped and cannot lend
promotion evidence to this theorem.

## 10. Promotion gates

`MonsterTheorem.MONSTER_THEOREM` becomes A-Tier only after all of:

1. exact request/source/package/target/slot/runner binding;
2. native `FINISHED` state;
3. exit code `0`;
4. public declaration readout;
5. complete accepted transitive axiom readout;
6. no `sorryAx`, project research axiom, or target-equivalent premise;
7. import/dependency audit accepted;
8. exact passing revision frozen;
9. separate final-certification authority record.

Native exit zero alone is a work pass, not final certification, database
admission, binary publication, or A-Tier promotion.

## 11. Scope boundary

The theorem covers universal positive-degree polynomial conversion of the full
source fibre. It does not claim a lower bound for arbitrary integer algorithms,
rational or division circuits, branching algorithms, one selected input, or
modulus-specific seed search.

## 12. Current state

```text
source prepared:              true
minimal work check prepared:  true
Worker-1 request submitted:   true
exact request readback:       true
static finite-field audit:    complete

QUEUED:                       UNKNOWN
RUNNING:                      UNKNOWN
FINISHED:                     UNKNOWN
exit code:                    unobserved
declaration readout:          unobserved
axiom readout:                unobserved
native work pass:             false
final certification:          false
database admission:           false
binary publication:           false
A-Tier promotion:             false
```

Missing, stale, inaccessible, or differently bound evidence remains `UNKNOWN`.
