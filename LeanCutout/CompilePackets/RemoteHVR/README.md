# Hilbert resolvent endpoints

This packet checks five final declarations from revision `29249c8ff158e97b20475320323206a29626e3b5` of [Hilber-Vector-Resolvent-Theory](https://github.com/randogelist/Hilber-Vector-Resolvent-Theory/tree/29249c8ff158e97b20475320323206a29626e3b5). Each check names Mathlib's `_root_.RiemannHypothesis` in its expected type and prints the declaration's axioms. The [declaration register](endpoints.json) identifies the defining modules and the check sources.

| ID | Statement |
| --- | --- |
| HVR01 | A finite measure on the real unit interval whose moments equal `actualNormalizedMoment n` for every natural number `n` implies RH. |
| HVR02 | `H00 → RiemannHypothesis` through the row-variation and spectral route. |
| HVR03 | `H00 ↔ RiemannHypothesis` using the spectral forward implication. |
| HVR04 | `H00 → RiemannHypothesis` through the positive-measure and analytic-resolvent route. |
| HVR05 | `H00 ↔ RiemannHypothesis` using the measure-resolvent forward implication. |

`H00` is the admissibility of `zeroBudgetCandidate`. It requires cancellation to vanish at every natural-number row. Both equivalences share the upstream converse from RH to `H00`. These results leave the existence of the HVR01 measure and the proof of `H00` open.

Staging reuses the 101 source modules and pinned dependency lock in the existing [POHilbert graph](../ProjectOwners/graphs/POHilbert.json). It verifies their Git blob IDs and the identity of the additional [RouteTwo module](upstream/RouteTwo.lean) against the upstream revision. The packet uses Lean 4.33.0 and Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`.

From the repository root in Leaner, with the pinned Lean and Lake on `PATH`, run

```sh
work=$(mktemp -d)
python3 LeanCutout/CompilePackets/RemoteHVR/packet.py "$work/hvr"
lake -d "$work/hvr" build
```

Leaner compiled all five checks and restored their 107 modules into a fresh Lake workspace with rebuilding disabled. A downstream Lean import checked the exact types again. Each declaration reported the same three axioms, `propext`, `Classical.choice`, and `Quot.sound`.
