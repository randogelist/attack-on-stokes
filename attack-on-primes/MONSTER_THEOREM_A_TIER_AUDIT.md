# MONSTER_THEOREM A-Tier audit

Branch: `main`  
Primary target: `MonsterTheorem.MONSTER_THEOREM`  
Classification: `FRESH_CERTIFICATION_READOUT_SUBMITTED_UNVERIFIED`

## 1. Target identity

The primary project theorem is:

```lean
MonsterTheorem.MONSTER_THEOREM
```

It is the positive-degree polynomial full-fibre seed-conversion lower bound. It
is distinct from:

```lean
FactorExtrema.Monster.MONSTER_THEOREM
```

which is a separate structural factor-extrema package. Native evidence for one
declaration cannot certify the other.

## 2. Exact theorem contract

For `p,r : Nat`, under:

```lean
[Fact (mersenne p).Prime]
h3  : 3 <= p
hr  : 2 <= r
hrp : r <= p
```

and for a positive-degree polynomial:

```lean
F : (ZMod (mersenne p))[X]
```

which maps every depth-`(p-2)` trace seed into the depth-`(r-2)` seed fibre,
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

## 4. Three-stage theorem core

```text
MonsterTheorem.Core
  -> MonsterTheorem.Core.Torus
      -> MonsterTheorem.Core.Algebra
          -> pinned NativeMathlib433
```

`MonsterTheorem.Core.Algebra` contains trace iteration, polynomial degree
growth, seed-set root counting, and the reciprocal-pair trace identity.

`MonsterTheorem.Core.Torus` contains the algebraic-closure root construction,
primitive-order proof, Frobenius swap, prime-field descent, injective trace
family, and exact Mersenne seed cardinality.

`MonsterTheorem.Core` contains only:

```text
degree_lower_of_full_fibre
MONSTER_THEOREM
```

The later expression-circuit and sharpness consequences remain in
`MonsterTheorem.lean`, outside the public-root certification path.

## 5. Fresh decisive readout

A new module was created specifically for the decisive transcript:

```text
attack-on-primes/MonsterTheorem/PublicRootCertificationWorkCheck.lean
module = MonsterTheorem.PublicRootCertificationWorkCheck
```

Exact source revision:

```text
a46ce068ab30afec827ae4a4b3b42f4bb8390072
```

Target:

```text
+MonsterTheorem.PublicRootCertificationWorkCheck:leanArts
```

The module imports only `MonsterTheorem.Core`, forces one arbitrary application
of the exact theorem, and emits exactly:

```lean
#check @MonsterTheorem.MONSTER_THEOREM
#print axioms MonsterTheorem.MONSTER_THEOREM
```

Its distinct module name prevents an older cached work-check artifact from
substituting for the requested declaration and axiom transcript.

Detailed audit:

```text
attack-on-primes/MONSTER_THEOREM_CERTIFICATION_READOUT_AUDIT.md
```

## 6. Exact Worker-1 request

```text
request = monster-theorem-cert-readout-a46ce068-e01-r1
source  = a46ce068ab30afec827ae4a4b3b42f4bb8390072
package = attack-on-primes
target  = +MonsterTheorem.PublicRootCertificationWorkCheck:leanArts
worker  = leaner-e-01
```

Scheduler publication:

```text
7075aaffc6d2f52d72394ebedd3c58ab578eb349
```

The immutable five-field binding was read back after publication.

The earlier algebra, torus, and public-root requests remain diagnostic or
historical. They are not additional requirements when the exact fresh readout
request itself passes.

## 7. Import boundary

The theorem-bearing chain imports only the required Mathlib foundation:

```text
Mathlib.NumberTheory.LucasLehmer
Mathlib.FieldTheory.Finite.Basic
Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
Mathlib.Tactic
```

No project research-provider module, generic factor-extrema receiver, selected
seed premise, root-count axiom, circuit-complexity axiom, free assembly map, or
theorem-equivalent premise is consumed.

## 8. Pinned-interface review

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

No defensible theorem-level correction was identified. Static review is not
Lean elaboration evidence.

## 9. Native evidence reader

Pinned reader:

```text
repository = randogelist/test
path       = monster-evidence/ReadMonsterTheoremCertificationReadoutNative.ps1
revision   = af7950d55cbf0d00ba9b2fe723a78b2807517eed
manifest   = monster-evidence/monster-theorem-certification-readout-manifest.json
```

Its binding fields match the installed native-diagnostics schema. It performs a
single local diagnostics-store read. It does not execute Lean or Lake, poll
GitHub or CI, or start or restart work.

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

## 10. Promotion gates

`MonsterTheorem.MONSTER_THEOREM` becomes A-Tier only after all of:

1. exact request/source/package/target/slot/runner binding;
2. native `FINISHED` state;
3. exit code `0`;
4. public declaration readout;
5. complete accepted transitive axiom readout;
6. no `sorryAx`, project research axiom, or target-equivalent premise;
7. dependency audit accepted;
8. exact passing revision frozen;
9. separate final-certification authority record.

Native exit zero alone is a work pass, not final certification, database
admission, binary publication, or A-Tier promotion.

## 11. Current state

```text
three-stage theorem core:       complete
fresh certification module:     complete
Worker-1 request:               SUBMITTED
exact request readback:         complete
reader/schema audit:            complete
static finite-field audit:      complete

QUEUED:                         UNKNOWN
RUNNING:                        UNKNOWN
FINISHED:                       UNKNOWN
exit code:                      unobserved
declaration readout:            unobserved
axiom readout:                  unobserved
native work pass:               false
final certification:            false
database admission:             false
binary publication:             false
A-Tier promotion:               false
```

Missing, stale, inaccessible, or differently bound evidence remains `UNKNOWN`.
