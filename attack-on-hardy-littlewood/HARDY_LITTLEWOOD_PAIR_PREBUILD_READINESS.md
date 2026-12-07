# Hardy–Littlewood pair prebuild readiness

Branch: `main`  
Target tier: B-Tier proposition-level prebuild  
Package: `attack-on-hardy-littlewood`  
Exact native target: `+AttackOnHardyLittlewood.PairWorkCheck:leanArts`

## Assessment

The source is ready for a first native work-check submission once one exact
`leaner-e` worker is assigned by the user. This readiness assessment concerns
only elaboration and dependency integrity of the proposition-level spine.
It is not a mathematical closure claim.

## Import graph

```text
Core -----------------------> Endpoint

PairCore -------------------> PairEndpoint
                                  |
                                  v
                              PairFrontier
                                  |
                                  v
                              PairPrebuild
                                  |
                 +----------------+----------------+
                 |                                 |
                 v                                 v
               Audit ------------------------> PairWorkCheck

AttackOnHardyLittlewood.lean imports the complete graph.
```

The graph is acyclic. `PairWorkCheck` imports `Audit`; `Audit` imports the
closed prebuild; the closed prebuild imports the decomposed frontier; the
frontier imports the public pair endpoints.

## Checked dependency boundary

The final mathematical receiver has the visible form

```text
RH
+ PAIR_LOGDERIV_GRAM_PACKAGE
+ classical/exact bridge package
-> Hardy-Littlewood for every fixed positive even gap.
```

The Gram package is assembled from exactly five named components:

```text
shiftBoxUniformity
diagonalIdentification
singularSeriesIdentification
movingMellinControl
subcriticalError
```

The AHVRPNT-facing route additionally requires `twoPointInput`. Neither
`AHVRPairInterface` nor `AHVRPairComponentInterface` derives that input from
fixed-test AHVRPNT reconstruction.

## Native capstone coverage

`HARDY_LITTLEWOOD_PAIR_B_TIER_PREBUILD_READY` forces elaboration through:

1. the direct RH plus opaque Gram receiver;
2. the decomposed five-component receiver;
3. the finite Toeplitz equivalence rib;
4. the AHVRPNT plus explicit two-point receiver;
5. the AHVRPNT component-facing receiver.

`Audit.lean` separately reports axioms for all public pair endpoints, all
component assembly endpoints, all synthetic prebuild endpoints, and the final
capstone.

## Static source conditions

- No local Lean, Lake, or kernel command was run.
- The package uses Lean `4.33.0` and currently requires no Mathlib dependency.
- No new `axiom`, `sorry`, `admit`, `native_decide`, `unsafe`, `partial`, or
  external implementation hook is intentionally present in the new Lean
  modules.
- The synthetic `True` model is visibly isolated in `PairPrebuild.lean`; it is
  not exported as evidence for any arithmetic proposition.
- The earlier affine-family track remains separate and unchanged in meaning.
- The root MMSM/QUANTUM_EXCLUSION project goal is unchanged.
- The observed provider remains
  `randogelist/workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78`;
  no provider-pin adoption is made.

## Exact submission binding

The immutable request must contain:

```text
repository: randogelist/attack-on-stokes
commit: <exact main head observed immediately before submission>
package: attack-on-hardy-littlewood
target: +AttackOnHardyLittlewood.PairWorkCheck:leanArts
worker: <explicitly assigned leaner-e slot>
```

The only current operational blocker is the missing explicit worker
assignment. Source publication does not itself authorize compilation.

## Expected interpretation of a result

An exit-zero result may establish a scoped native work pass for the abstract
B-Tier prebuild at the exact request binding. It would not prove the Gram
frontier, RH, Hardy–Littlewood, the affine companion theorem, or any prime-pair
asymptotic. It would not be final certification, database admission, or
published binary evidence.

A failed result should be repaired against the exact diagnostics and submitted
under a new immutable request. No fallback to assistant-local Lean execution is
permitted.
