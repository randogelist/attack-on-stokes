# RHRED results at the URH receiver

**Use `RHRed.RadialOrbit.closedRH` for all three measured applications.**
It adds 97,228 compound nodes to each receiver. The standalone winner,
`RHRed.RadialCheck.radialRH`, adds 27,671,761. The difference is
**27,574,533 nodes per application**, a 99.65% reduction in the added
cost. These applications share dependencies, so the three savings
cannot be summed to price a combined proof.

[Leaner 7 work check](https://github.com/randogelist/test/actions/runs/50601505537/job/156137355488)
on [source a4e701d65](https://github.com/randogelist/attack-on-stokes/tree/a4e701d6538e7d136832cecb06d796708655b326/rh-red/urh-receiver)
finished at 08:55:53 UTC on 20 December 2026 with exit code 0.
The [private scheduler request](https://github.com/randogelist/test/blob/fcd42f8af52ea669c1993426be6890dd6eeec8bf/requests/rhred-urh-e07-a4e701d6538e-03.json)
bound `rh-red/urh-receiver` and `+RHRedURH.Check:leanArts`.
All three modules and 24 applications passed. This result is scoped to
that revision and excludes later attachments.

## Applying the result

Import `RHRedURH.Check` for the generated declarations in the table.
For a smaller import list, use `RHRedURH.Receiver` and
`RHRed.RadialOrbitDirect` and apply the corresponding receiver theorem
to `RHRed.RadialOrbit.closedRH`. The comparison used these applications
directly. The `radialPrincipal`, `radialSix` and `radialCofinal` names
in [RHRedURH.lean](RHRedURH.lean) retain the original RadialCheck control.

| Measured theorem | Receiver before application | Applied total | Scope |
|---|---:|---:|---|
| `RHRedURH.Check.applied.principal.r3` | 145,481,603 | 145,578,831 | Literal xi input, ordered moment match and WX06 budget |
| `RHRedURH.Check.applied.six.r3` | 145,872,494 | 145,969,722 | Conditional selected URH through the six inputs |
| `RHRedURH.Check.applied.cofinal.r3` | 145,760,084 | 145,857,312 | Conditional selected URH through direct descent |

All eight standalone proofs and the principal applications used only
`propext`, `Classical.choice` and `Quot.sound`. The six-input and
cofinal applications also used `TheEndOfRH.RHAxioms.RHAX00_FAMILY_DATA`.
Those two conclusions retain the [receiver hypotheses](README.md#what-the-proof-supplies),
including the residual family models. The cofinal receiver does not
produce a split-prime estimate. These costs concern different implications.

## Why the ranking changed

Each of the three receivers already reaches declarations accounting
for 144,044,209 of the direct orbit proof's 144,141,436 nodes. Only
97,227 supplier nodes and one application node are new. The standalone
winner has fewer nodes, but only 112,708,118 of them overlap the
receiver. The [scanner](RHRedURH/Check.lean) found the same shared and
added costs for a given supplier in all three receivers.

| Index | Supplier | Standalone | Shared | Added | Principal total | Six total | Cofinal total |
|---|---|---:|---:|---:|---:|---:|---:|
| r0 | `RHRed.RadialCheck.radialRH` | 140,379,878 | 112,708,118 | 27,671,761 | 173,153,364 | 173,544,255 | 173,431,845 |
| r1 | `RHRed.TransferDescent.bestRH` | 140,382,834 | 112,708,189 | 27,674,646 | 173,156,249 | 173,547,140 | 173,434,730 |
| r2 | `RHRed.ClosedTrials.joined` | 142,864,838 | 113,494,533 | 29,370,306 | 174,851,909 | 175,242,800 | 175,130,390 |
| r3 | `RHRed.RadialOrbit.closedRH` | 144,141,436 | 144,044,209 | 97,228 | 145,578,831 | 145,969,722 | 145,857,312 |
| r4 | `RHRed.ClosedTrials.Projection.closedRH` | 140,441,781 | 112,699,351 | 27,742,431 | 173,224,034 | 173,614,925 | 173,502,515 |
| r5 | `RHRed.ClosedTrials.Factorial.closedRH` | 140,400,161 | 112,699,307 | 27,700,855 | 173,182,458 | 173,573,349 | 173,460,939 |
| r6 | `RHRed.ClosedTrials.Radial.closedRH` | 140,413,336 | 112,693,452 | 27,719,885 | 173,201,488 | 173,592,379 | 173,479,969 |
| r7 | `RHRed.ClosedTrials.Orbit.closedRH` | 140,434,131 | 112,699,023 | 27,735,109 | 173,216,712 | 173,607,603 | 173,495,193 |

For each of the 24 rows in the [machine-readable table](measurements.csv),
the applied total equals the template count plus the added count.
The added count equals the standalone count plus one minus the shared
count. The best supplier in isolation and the best under each receiver
were determined independently. These are structural node counts. Exact
LeanExport ERC for the receiver applications was not measured.
