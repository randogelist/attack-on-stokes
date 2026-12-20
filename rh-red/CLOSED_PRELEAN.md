# Closed radial and Galois candidates

**Pre-Lean source · 20 December 2026.** The target is the unmodified
`_root_.RiemannHypothesis`. Each proposed proof supplies its arithmetic
input. No fourth-power shell bound occurs among the premises. Native
elaboration, the generated proofs and their sizes are unverified.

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
