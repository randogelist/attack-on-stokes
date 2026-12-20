# Closed radial and Galois candidates

**Native work check · 20 December 2026.** [Leaner 7](https://github.com/randogelist/test/actions/runs/50583697624/job/156082270519)
finished [e5ceac92a](https://github.com/randogelist/attack-on-stokes/commit/e5ceac92a3bac8182b596ee1b7c1b0e40bddeb78)
with exit code 0. The eight modules contain 507 lines. All seven roots
have the same closed type `_root_.RiemannHypothesis` and the same three
reported axioms `propext`, `Classical.choice` and `Quot.sound`.
No fourth-power shell bound occurs among their premises.

| Root | Compound nodes |
|---|---:|
| `RHRed.TransferDescent.bestRH` | 140,382,834 |
| `RHRed.ClosedTrials.Factorial.closedRH` | 140,400,161 |
| `RHRed.ClosedTrials.Radial.closedRH` | 140,413,336 |
| `RHRed.ClosedTrials.Orbit.closedRH` | 140,434,131 |
| `RHRed.ClosedTrials.Projection.closedRH` | 140,441,781 |
| `RHRed.ClosedTrials.joined` | 142,864,838 |
| `RHRed.RadialOrbit.closedRH` | 144,141,436 |

The incumbent won this comparison. The separate Worker 4 proof
`RHRed.RadialCheck.radialRH` uses 140,379,878 nodes. The
[URH package](urh-receiver/README.md) includes it as the eighth supplier.
Each reported count belongs to its own revision and target.

## Entry points

The direct route is `+RHRed.RadialOrbitDirect:leanArts`. It can be checked
without the compression machinery. The complete comparison is
`+RHRed.ClosedPreleanCheck:leanArts` in package `rh-red`. That entry point
imports all eight new modules, including itself in the count. The ordinary
`+RHRed:leanArts` target stays unchanged.

| Module | What to inspect |
|---|---|
| [RadialOrbit](RHRed/RadialOrbit.lean) | The count of translated thick places, two-weight sum and replacement of `Data.remainder_eq` |
| [RadialOrbitDirect](RHRed/RadialOrbitDirect.lean) | The explicit proof of `FixedPrimeBound` and its closed application |
| [CandidateFold](RHRed/CandidateFold.lean) | The direct join of the projected proof and the folded criterion, plus the common substitution and folding code |
| [ProjectedFold](RHRed/ProjectedFold.lean) | Control using the projected arithmetic proof without further substitutions |
| [ProjectedFactor](RHRed/ProjectedFactor.lean) | Control plus the elementary factorial bound |
| [ProjectedRadial](RHRed/ProjectedRadial.lean) | Factorial bound plus the radial finite prime identity |
| [ProjectedOrbit](RHRed/ProjectedOrbit.lean) | Factorial bound plus the new remainder proof, which uses that radial identity |
| [ClosedPreleanCheck](RHRed/ClosedPreleanCheck.lean) | Seven whole-proof scans, including the incumbent, with the remaining count after each scan |

## Arithmetic change

For one index $\nu$, let $u$ and $v$ be the two positive-part weights at
$x$ and $x_1$. Each top contributes the common value $v$ plus $u-v$ if
its translate is thick. The existing Galois reindexing transports the
second contribution to the thick places. With $T$ tops and $H$ thick
places, the sum is

$$
T\,\lambda_1(\nu)v+H\,\lambda_{N_0}(\nu)(u-v).
$$

The same split applies to the log weights. It avoids counting either
complement. [Radial.lean](RHRed/Radial.lean) then identifies the two finite
weights with the prime errors at the respective scales. The direct proof
uses the existing admissible data, `RHRed.coarseWindow` and
`RHNative.CompactPrimeError.star_inequality`. It retains the arithmetic
work behind the latter inequality, including the twist construction.

The [compact remainder proof](../LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/New/Endgame/ShortAndEnough.lean#L86-L112)
and [Galois action on the places](../LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/New/Data/Different.lean#L126-L141)
specify the exact identities being reused. No analytic continuation is
transported by a general automorphism of the complex numbers.

## Comparison rules

The two direct candidates are `RHRed.RadialOrbit.closedRH` and
`RHRed.ClosedTrials.joined`. The four generated names end in
`Projection.closedRH`, `Factorial.closedRH`, `Radial.closedRH` and
`Orbit.closedRH` under `RHRed.ClosedTrials`. Each trial starts from
`RHRed.projectedBound` and keeps `RHRed.LargeDescent.criterion` fixed.
A trial looks up renamed arithmetic inputs by statement in the reachable
graph. It rejects ambiguous matches, checks each replacement at the old
type, and tests for the old inputs again after folding. The comparison
rejects references to another measured RH endpoint.

The incumbent is `RHRed.TransferDescent.bestRH`. The final scan compares
the exact conclusion and axiom set, counts each reachable declaration
once, and keeps the incumbent in a tie for first. The smallest measured
proof is reported by name. No alias is added to its graph. A lower
compound-node total is a structural improvement. Exact ERC requires a
separate uncompressed LeanExport count.
