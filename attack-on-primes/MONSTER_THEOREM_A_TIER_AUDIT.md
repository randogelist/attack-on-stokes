# MONSTER_THEOREM A-TIER AUDIT

Branch: `main`  
Target: `MonsterTheorem.MONSTER_THEOREM`  
Classification: `A_TIER_CANDIDATE_PREPARED_UNVERIFIED`

## 1. Target identity

The concrete target is the declaration in `MonsterTheorem.lean`:

```lean
MonsterTheorem.MONSTER_THEOREM
```

It is distinct from the generic conditional receiver:

```lean
FactorExtrema.Monster.MONSTER_THEOREM
```

The generic receiver packages five supplied propositions. Its native pass can
establish conditional formal closure only. It cannot certify the concrete
polynomial lower-bound theorem.

## 2. Concrete theorem

For `p,r : Nat`, under

```lean
[Fact (mersenne p).Prime]
h3  : 3 <= p
hr  : 2 <= r
hrp : r <= p
```

and for a positive-degree polynomial

```lean
F : (ZMod (mersenne p))[X]
```

which maps every full depth-`p` trace seed into the target depth-`r` seed
fibre, the theorem concludes

```lean
2 ^ (p - r) <= F.natDegree
```

The prime-Mersenne condition is an explicit ordinary theorem hypothesis. The
theorem does not claim that every Mersenne number is prime.

## 3. Direct mathematical spine

```text
seedSet_card_of_torus
    -> mersenne_seedSet_card
    -> degree_lower_of_full_fibre
    -> MONSTER_THEOREM
    -> Circuit.degree_le
    -> MONSTER_THEOREM_CIRCUIT
    -> MONSTER_THEOREM_SHARP
```

The final sharpness theorem gives both the universal circuit-depth lower bound
and a repeated-squaring circuit attaining depth `p-r`.

## 4. Import boundary

`MonsterTheorem.lean` imports only:

```text
Mathlib.NumberTheory.LucasLehmer
Mathlib.FieldTheory.Finite.Basic
Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
Mathlib.Tactic
```

No project research-provider module is imported into the concrete root.

Static inspection of the exact source found no `sorry`, `admit`, or `unsafe`
declaration. The word `axiom` appears only in explanatory prose stating that
the seed-cardinality theorem does not assume a root-count axiom. Static
inspection is not a declaration-level axiom readout.

## 5. Direct work check

Prepared source revision:

```text
59847a1e1697fa0b6e581cb0daa24daf02f15e61
```

Module:

```text
attack-on-primes/MonsterTheoremWorkCheck.lean
```

Lake target:

```text
+MonsterTheoremWorkCheck:leanArts
```

The module re-exports the polynomial root, circuit lower bound, and sharpness
statements and requests axiom readouts for the full direct dependency chain.

Immutable worker-1 request:

```text
monster-theorem-workcheck-59847a1e-e01-r1
```

Scheduler publication:

```text
2e242709a6f5c2369145f59c0db998a93b6bb3db
```

## 6. Conditional receiver request

The separate generic-spine request is:

```text
monster-spine-1acff7b1-e01-r1
```

It targets:

```text
+FactorExtremaMonsterSpineWorkCheck:leanArts
```

Its success would justify the chat signal:

```text
!!!! conditional formal closure
```

It would not by itself promote the concrete theorem.

## 7. Promotion gates

The concrete root becomes A-Tier only after all of the following are recorded:

1. exact request/source/target/worker binding;
2. native E-worker `FINISHED` state;
3. exit code `0`;
4. expected declaration and axiom readout;
5. no `sorryAx`, project research axiom, or target-equivalent premise;
6. import/dependency audit accepted;
7. exact passing revision frozen;
8. separate final-certification record.

A native work pass is not final certification, database admission, or binary
publication.

## 8. Scope boundary

The theorem covers universal positive-degree polynomial conversion and the
corresponding division-free single-input arithmetic-circuit model. It does not
claim a lower bound for arbitrary integer algorithms, rational circuits,
branching algorithms, a single selected seed, or modulus-specific search.

## 9. Machine-readable evidence ledger

The fail-closed record is:

```text
attack-on-primes/MONSTER_THEOREM_A_TIER_EVIDENCE.json
```

It freezes:

- the concrete theorem identity and exact source revision;
- the direct import and dependency spine;
- Lean `4.33.0` and the local `NativeMathlib433` foundation;
- the exact worker-1 request binding;
- the distinction from the generic conditional receiver;
- all native, axiom, certification, admission, and publication gates.

Until matching native evidence is inserted, `FINISHED`, exit code, diagnostics,
axiom readout, final certification, database admission, binary publication,
and A-Tier promotion remain false or `UNKNOWN`. Missing or stale observation
cannot be interpreted as a pass.

## 10. Strict concrete capstone

The direct theorem family is additionally bundled without new mathematical
premises in:

```text
attack-on-primes/MonsterTheoremStrict.lean
```

Prepared source revision:

```text
1ad37248d4ab4df7043eb3ff32096e05f9d2e592
```

Root declaration:

```lean
MonsterTheorem.Strict.MONSTER_THEOREM_STRICT_CAPSTONE
```

The package contains direct proofs of:

```text
SeedCardinalityStatement
PolynomialLowerBoundStatement
CircuitLowerBoundStatement
SharpnessStatement
```

Every field is discharged by `mersenne_seedSet_card`, `MONSTER_THEOREM`,
`MONSTER_THEOREM_CIRCUIT`, or `MONSTER_THEOREM_SHARP`. The capstone does not
consume the generic factor-extrema receiver, a project research gate, a free
assembly map, a selected-seed premise, or a target-equivalent premise.

Its native target is:

```text
+MonsterTheoremStrictWorkCheck:leanArts
```

The exact worker-1 request is:

```text
monster-strict-capstone-1ad37248-e01-r1
```

Scheduler publication:

```text
5c7eef7e3ff7ca14bb1725f78d9a0c5ceb506be1
```

The separate fail-closed ledger is:

```text
attack-on-primes/MONSTER_THEOREM_STRICT_CAPSTONE_EVIDENCE.json
```

This strict package is a source-level root assembly. Its submission does not
establish a native pass, final certification, database admission, publication,
or A-Tier promotion.

## 11. Exact optimality promotion root

The polynomial lower bound is now paired with an explicit converter attaining
it in:

```text
attack-on-primes/MonsterTheoremOptimality.lean
```

Exact prepared revision:

```text
29ef76dc607eb462f256c905724661936d181454
```

The converter object stores exactly:

```text
- a polynomial over ZMod (mersenne p);
- positive degree;
- correctness on the complete depth-(p-2) source fibre.
```

The canonical converter is the `(p-r)`-fold trace iterate. Its degree is
exactly `2^(p-r)`, so the polynomial theorem is non-vacuous and sharp:

```lean
MonsterTheorem.Optimality.MONSTER_THEOREM_POLYNOMIAL_OPTIMALITY
```

The final source-side promotion root combines exact polynomial optimality with
the existing exact arithmetic-circuit sharpness theorem:

```lean
MonsterTheorem.Optimality.MONSTER_THEOREM_PROMOTION_ROOT
```

This adds no hypothesis beyond those of the concrete theorem. It does not use
the generic factor-extrema receiver, a project research gate, a free assembly
map, a selected-seed premise, or a target-equivalent premise.

Native target:

```text
+MonsterTheoremOptimalityWorkCheck:leanArts
```

Worker-1 request:

```text
monster-optimality-29ef76dc-e01-r1
```

Scheduler publication:

```text
773ce4f0238fc131a0a7d45f3b455461adad1208
```

Fail-closed evidence record:

```text
attack-on-primes/MONSTER_THEOREM_PROMOTION_ROOT_EVIDENCE.json
```

This is the preferred source-side promotion root because it records both lower
bounds and matching witnesses. Native success and acceptable axiom readout are
still unobserved, and no A-Tier promotion follows from source preparation or
request publication alone.
