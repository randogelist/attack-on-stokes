# MONSTER_THEOREM — isolated public-root audit

Branch: `main`  
Target: `A-Tier`  
Declaration: `MonsterTheorem.MONSTER_THEOREM`  
Exact source candidate: `ff8d259fe8b2bda1b374879cb27bf81635b975bb`  
Worker request: `monster-theorem-core-root-ff8d259f-e01-r1`  
Classification: `STATIC_CORE_SPLIT_AUDIT_NOT_NATIVE_VERIFICATION`

## 1. Purpose

The public polynomial lower bound previously shared one source module with its
later expression-circuit and sharpness consequences.  The source has been split
without changing the public declaration or proof statement.

The exact theorem core is now:

```text
attack-on-primes/MonsterTheorem/Core.lean
module = MonsterTheorem.Core
```

The supplementary consequence layer remains:

```text
attack-on-primes/MonsterTheorem.lean
module = MonsterTheorem
```

`MonsterTheorem` imports `MonsterTheorem.Core`, so all existing downstream
imports continue to expose the same declarations.

## 2. Public theorem dependency surface

The minimal public-root target now has the exact project chain:

```text
MonsterTheorem.PublicRootWorkCheck
  -> MonsterTheorem.Core
      -> pinned NativeMathlib433 imports
```

It no longer elaborates these project layers:

```text
MonsterTheorem expression-circuit consequences
MonsterTheoremOptimality
MonsterTheoremStraightLine
MonsterTheoremATierRoot
FactorExtrema.Monster
```

The theorem-bearing core contains:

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
seedSet_card_of_torus
mersenne_seedSet_card
degree_lower_of_full_fibre
MONSTER_THEOREM
```

The private reciprocal-pair and prime-field descent lemmas remain in the same
module as the theorem that consumes them.

## 3. Declaration preservation

The namespace and public declaration are unchanged:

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

Its proof still uses only:

```text
mersenne_seedSet_card
degree_lower_of_full_fibre
natural-number arithmetic discharged by omega
```

The source split adds no theorem hypothesis, research gate, selected seed,
free assembly map, target-equivalent premise, or project axiom.

## 4. Lake target

Both `MonsterTheorem.Core` and `MonsterTheorem.PublicRootWorkCheck` are
submodules of the already registered `MonsterTheorem` library. No `lakefile`
change or additional library registration is required.

The preferred target remains:

```text
+MonsterTheorem.PublicRootWorkCheck:leanArts
```

Its work-check imports `MonsterTheorem.Core` directly and emits only:

```lean
#check @MonsterTheorem.MONSTER_THEOREM
#print axioms MonsterTheorem.MONSTER_THEOREM
```

## 5. Exact source identities

At the submitted revision:

```text
attack-on-primes/MonsterTheorem/Core.lean
  blob 116da59b602fbf220aea613bcdc3db4747ea1942

attack-on-primes/MonsterTheorem.lean
  blob 0eb4a4d5ca63ed444d8bef225dcbb9919ef3b2a0

attack-on-primes/MonsterTheorem/PublicRootWorkCheck.lean
  blob 475634702bd8729d7c8429c4914fd44d84792f2d
```

The blob identifiers are GitHub readback metadata, not a separately performed
hash operation.

## 6. Worker-1 binding

```text
repository = randogelist/attack-on-stokes
commit     = ff8d259fe8b2bda1b374879cb27bf81635b975bb
package    = attack-on-primes
target     = +MonsterTheorem.PublicRootWorkCheck:leanArts
worker     = leaner-e-01
request    = monster-theorem-core-root-ff8d259f-e01-r1
```

Scheduler publication:

```text
52e10f994f5372d280f42e20ef1103642b88e961
```

## 7. Evidence boundary

This audit is static source inspection. It does not establish:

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
