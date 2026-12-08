# MONSTER_THEOREM — DEPENDENCY AND PREMISE AUDIT

Branch: `main`  
Target: `MonsterTheorem.ATier.MONSTER_THEOREM_A_TIER_ROOT`  
Exact source revision under review: `16304b2c9ffc283a89dfb65761df4d5a3c6b3043`  
Classification: `STATIC_DEPENDENCY_AUDIT_NOT_NATIVE_CERTIFICATION`

## 1. Purpose

This audit freezes the source-level dependency and assumption boundary of the
final Monster theorem root. It does not claim native elaboration, transitive
axiom freedom, final certification, database admission, or binary publication.

## 2. Exact project import chain

At the exact source revision, the project-side import chain is:

```text
MonsterTheoremATierRoot
    -> MonsterTheoremStraightLine
        -> MonsterTheoremOptimality
            -> MonsterTheorem
                -> Mathlib.NumberTheory.LucasLehmer
                -> Mathlib.FieldTheory.Finite.Basic
                -> Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
                -> Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
                -> Mathlib.Tactic
```

No other project module is imported into this chain.

In particular, the chain does not import:

```text
FactorExtremaMonsterSpine
FactorExtremaStructural
MersenneShortenedHarness
MonsterTheoremRigidity
any SiegUndHeil module
any project-specific research-gate package
```

The presence of unrelated `lean_lib` entries in `attack-on-primes/lakefile.toml`
registers package targets only. It does not place those libraries in the import
closure of `MonsterTheoremATierRoot`.

## 3. Foundation binding

The package uses:

```text
leanprover/lean4:v4.33.0
```

and one local path dependency:

```text
NativeMathlib433
path = ../LeanCutout/NativeMathlib/Mathlib433
```

The committed Lake manifest contains that single path dependency and marks the
package as fixed-toolchain. No external unpinned Git dependency is introduced
by the AttackOnPrimes package configuration.

This is a static manifest statement. Native execution must still verify that
the assigned E-worker used the expected installed toolchain and compatible
compiled dependency cache.

## 4. Root theorem premises

The final root has exactly these explicit parameters:

```lean
{p r : Nat}
[Fact (mersenne p).Prime]
h3  : 3 <= p
hr  : 2 <= r
hrp : r <= p
```

The prime-Mersenne input is an ordinary theorem hypothesis. The theorem does
not assert that every Mersenne number is prime.

No converter is supplied as a root premise. Instead, the package proves
universal lower bounds over converter structures and separately constructs
canonical attaining converters.

## 5. Converter premise boundary

The quantified polynomial converter contains:

```text
- a polynomial over ZMod (mersenne p);
- positive degree;
- correctness on the complete source seed fibre.
```

The quantified shared straight-line converter contains:

```text
- a typed register program;
- positive output degree;
- correctness on the complete source seed fibre.
```

These are model membership and correctness hypotheses. They do not state the
lower-bound conclusions and are not target-equivalent premises.

The root also supplies canonical witnesses internally:

```text
polynomial witness:       traceIter X (p-r)
expression witness:       Circuit.iterate (p-r)
straight-line witness:    StraightLine.traceProgram ... (p-r)
```

Consequently the optimality components are explicitly non-vacuous.

## 6. Direct theorem dependencies

The final package fields are discharged by:

```text
MonsterTheorem.mersenne_seedSet_card
MonsterTheorem.Optimality.MONSTER_THEOREM_POLYNOMIAL_OPTIMALITY
MonsterTheorem.MONSTER_THEOREM_SHARP
MonsterTheorem.StraightLine.MONSTER_THEOREM_STRAIGHT_LINE_OPTIMALITY
```

The final assembly is a structure constructor whose fields are proofs of five
explicit propositions. It uses no free assembly map and introduces no new
mathematical assumption.

## 7. Static token inspection

At the exact source revision, static inspection of the four project source
modules in the chain found no source declaration using:

```text
sorry
admit
unsafe
axiom
```

An occurrence of the word `axiom` in explanatory prose is not an axiom
declaration. Static token inspection cannot establish the absence of
`Classical.choice`, `propext`, `Quot.sound`, `sorryAx`, or any transitive axiom
in elaborated declarations. The request-bound native `#print axioms` output is
a mandatory separate gate.

## 8. Exact work-check boundary

The exact submitted work-check imports only:

```lean
import MonsterTheoremATierRoot
```

It requests declaration readout for the five component statements, the package,
the five component proofs, and the final root. It requests `#print axioms` for
each component proof and for:

```lean
MonsterTheorem.ATier.MONSTER_THEOREM_A_TIER_ROOT
```

The immutable worker assignment is:

```text
request = monster-a-tier-root-16304b2c-e01-r1
worker  = leaner-e-01
source  = 16304b2c9ffc283a89dfb65761df4d5a3c6b3043
target  = +MonsterTheoremATierRootWorkCheck:leanArts
```

## 9. Native evidence still required

This static audit closes only the source-level import and premise review. Final
promotion still requires all of the following from the exact request binding:

1. native `FINISHED` receipt;
2. exit code `0`;
3. expected declaration output;
4. complete and acceptable `#print axioms` output;
5. no `sorryAx` or project research axiom;
6. confirmation of the exact source, package, target, worker, toolchain, and
   dependency foundation;
7. final-certification record distinct from the ordinary native work pass.

Missing, stale, or differently bound evidence remains `UNKNOWN` and cannot be
used for promotion.
