# MONSTER_THEOREM — three-stage isolated public-root audit

Branch: `main`  
Target: `A-Tier`  
Declaration: `MonsterTheorem.MONSTER_THEOREM`  
Exact source candidate: `6627cd641822ba907e3d966da47003647f5da17d`  
Assigned worker: `leaner-e-01`  
Classification: `STATIC_THREE_STAGE_SPLIT_AUDIT_NOT_NATIVE_VERIFICATION`

## 1. Purpose

The public polynomial lower bound is now separated into three source stages
without changing any public declaration name or theorem statement:

```text
MonsterTheorem.Core.Algebra
  -> MonsterTheorem.Core.Torus
      -> MonsterTheorem.Core
          -> MonsterTheorem.PublicRootWorkCheck
```

This split localizes the highest-risk finite-field construction. The final
public-root target no longer shares a source file with trace-algebra proofs,
torus cardinality proofs, expression circuits, straight-line programs,
optimality wrappers, aggregate A-Tier packages, or the separate
`FactorExtrema.Monster` theorem.

## 2. Algebra stage

```text
attack-on-primes/MonsterTheorem/Core/Algebra.lean
module = MonsterTheorem.Core.Algebra
```

It contains:

```text
traceIter
traceIter_add
map_traceIter
eval_traceIter
degree_traceIter
degree_seedPolynomial
seedSet
mem_seedSet
card_successful_inputs_le
seedSet_card_upper
traceIter_pair
```

Its diagnostic target is:

```text
+MonsterTheorem.Core.AlgebraWorkCheck:leanArts
```

The work-check forces arbitrary uses of the degree, seed-cardinality-upper-bound,
and reciprocal-pair statements and requests declaration and transitive axiom
readouts for the complete public algebra surface.

## 3. Torus stage

```text
attack-on-primes/MonsterTheorem/Core/Torus.lean
module = MonsterTheorem.Core.Torus
```

It imports only the algebra stage and contains the private reciprocal-pair zero
lemma, private quadratic trace-fibre lemma, private prime-field descent lemma,
and the public exact cardinality theorems:

```text
seedSet_card_of_torus
mersenne_seedSet_card
```

Its diagnostic target is:

```text
+MonsterTheorem.Core.TorusWorkCheck:leanArts
```

This stage isolates the algebraic-closure root construction, primitive-order
argument, Frobenius swap, prime-field descent, injective trace family, and
Mersenne specialization.

## 4. Final degree stage

```text
attack-on-primes/MonsterTheorem/Core.lean
module = MonsterTheorem.Core
```

It imports the torus stage and contains only:

```text
degree_lower_of_full_fibre
MONSTER_THEOREM
```

The decisive target remains:

```text
+MonsterTheorem.PublicRootWorkCheck:leanArts
```

The minimal work-check imports `MonsterTheorem.Core` directly, forces one
arbitrary application of the exact theorem, and emits only:

```lean
#check @MonsterTheorem.MONSTER_THEOREM
#print axioms MonsterTheorem.MONSTER_THEOREM
```

A successful algebra or torus diagnostic cannot replace a successful exact
public-root request. Conversely, an exact public-root pass already elaborates
both imported stages, so the diagnostic requests are not additional promotion
prerequisites.

## 5. Declaration preservation

The public declaration remains:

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

The split adds no hypothesis, research gate, selected seed, free assembly map,
root-count axiom, circuit-complexity axiom, target-equivalent premise, or
project axiom.

`attack-on-primes/MonsterTheorem.lean` still imports `MonsterTheorem.Core` and
provides the later circuit and sharpness consequences under their original
names. Existing downstream imports therefore retain the same public API.

## 6. Lake target admissibility

All new modules are submodules of the already registered `MonsterTheorem`
Lean library. Under the pinned Lake module model, no additional `lean_lib`
registration is required.

The exact module targets are:

```text
+MonsterTheorem.Core.AlgebraWorkCheck:leanArts
+MonsterTheorem.Core.TorusWorkCheck:leanArts
+MonsterTheorem.PublicRootWorkCheck:leanArts
```

## 7. Exact source identities

At source revision `6627cd641822ba907e3d966da47003647f5da17d`:

```text
MonsterTheorem/Core/Algebra.lean
  blob 65b101b075e21e39def46a322ef122610cbc39dc

MonsterTheorem/Core/Torus.lean
  blob 5bb4862ec3d52e7ee9c7a46d5e5f58a70165edfb

MonsterTheorem/Core.lean
  blob 342c507304e74f322aa96368d28310cc0a9c6f6d

MonsterTheorem/Core/AlgebraWorkCheck.lean
  blob 298d907dd830c1c867cfcf275a148a8bbe9ba10b

MonsterTheorem/Core/TorusWorkCheck.lean
  blob 3373b4664c8abbae4c7406251a2128949a3bdbec

MonsterTheorem/PublicRootWorkCheck.lean
  blob 475634702bd8729d7c8429c4914fd44d84792f2d
```

These are GitHub readback metadata, not separately computed hashes.

## 8. Exact Worker-1 bindings

```text
algebra request = monster-theorem-algebra-6627cd64-e01-r1
algebra target  = +MonsterTheorem.Core.AlgebraWorkCheck:leanArts

torus request   = monster-theorem-torus-6627cd64-e01-r1
torus target    = +MonsterTheorem.Core.TorusWorkCheck:leanArts

root request    = monster-theorem-root-6627cd64-e01-r1
root target     = +MonsterTheorem.PublicRootWorkCheck:leanArts

source          = 6627cd641822ba907e3d966da47003647f5da17d
package         = attack-on-primes
worker          = leaner-e-01
scheduler head  = acf7a0c54b01d991ae8219460eaa736ff795e099
```

All three immutable five-field bindings were read back after publication.

## 9. Native evidence reader

The one-shot local reader is:

```text
randogelist/test
monster-evidence/ReadMonsterTheoremThreeStageNative.ps1
revision 20599acec660ad00e80e2adc301af4eeeff8128f
```

It evaluates all three exact bindings but treats only the public-root result as
decisive. It executes no Lean or Lake command, performs no GitHub/CI status
polling, and starts or restarts no work.

## 10. Evidence boundary

This audit establishes static source separation, declaration preservation,
target admissibility, and exact request publication only. It does not establish:

```text
scheduler pickup
native execution
Lean elaboration
FINISHED
exit code 0
declaration output
axiom output
native work pass
final certification
database admission
binary publication
A-Tier promotion
```

Missing or inaccessible native evidence remains `UNKNOWN`.
