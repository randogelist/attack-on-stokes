# Native endpoint checks

## Compiled upstream milestones

Leaner verified 23 additional named declarations on Lean 4.33.0 and Mathlib `db584cd6`. Each packet passed a fresh cache restore with rebuilding disabled and a downstream import. The axiom audits reported only `propext`, `Classical.choice`, and `Quot.sound`. The [remote milestone register](remote-goals.json) records the source revisions, theorem owners, checks and verification receipts.

| Upstream | Verified milestone |
| --- | --- |
| [QQRH](RemoteQQRH/README.md) | The Riemann zeta function has no zero in the open critical strip where `abs(Im s) < 13 abs(Re s − 1/2)`. The packet also checks finite-radius positivity and identifies the remaining angular sign condition equivalent to RH. |
| [Hilbert–Vector Resolvent Theory](RemoteHVR/README.md) | One finite measure on [0, 1] realizing `actualNormalizedMoment n` for every n implies RH. Two routes establish HVR's zero-budget criterion `H00 ↔ RiemannHypothesis`. Applying these HVR implications requires the measure or a proof of `H00`. |
| [AHVRPNT](RemoteAHVR/README.md) | A lower bound for the logarithm of the finite cyclotomic product for every factorial modulus `j!` with `j ≥ 3`. |
| [Ising Criticality](ProjectOwners/verification/POIsingFormula.json) | `PO10` certifies the q = 3 square-loop formula rounded to eight decimal places in dimensions 3–11. Identifying those values with physical thresholds remains open. `PO11` proves that √q/(1 + √q) is irrational precisely for nonsquare natural q. |
| [Methboke](RemoteMethboke/README.md) | The periodic Weak Fourierman theorem gives global smooth continuation assuming a finite Fourier budget. The periodic Ehrenfest obstruction assumes its stopped commutator bound. |

The Ising checks use the project-owner staging command. From the repository root, run

```sh
work=$(mktemp -d)
python3 LeanCutout/CompilePackets/ProjectOwners/packet.py stage POIsingFormula "$work/ising"
lake -d "$work/ising" build
```

## Original 187 selectors

The original 187 selectors use Lean sources tracked in this checkout. Each selector imports the module that defines its declaration and issues a qualified `#check`. The selectors can be checked independently on their pinned foundation.

| Selection | Source and package binding |
|---|---|
| FG01–FG24 · periodic FDSN and shared support | [Periodic selector](PeriodicFDSN/packet.py) and [declaration register](PeriodicFDSN/endpoints.json). Select one declaration, `gauge` for the original eight, or `all` for all 24 on the same 263-module graph. |
| BA01–BA05 · bridge anchors | [Bridge selector](BridgeAnchors/packet.py) and [declaration register](BridgeAnchors/endpoints.json). BA01–BA02 use the pinned Methboke foundation. BA03–BA05 use the pinned Euler foundation. The [Batch 73 source register](../BATCH_73_IMPORT_CLOSURE.json) covers both graphs. |
| A01–A36 · AHVRPNT v12 | [Native Lake workspace](AHVRPNT/) and [declaration register](AHVRPNT/endpoints.json). The default target checks all 36 declarations. The root workspace keeps the AHVR, compact GRH, HVR Three and HVR Resolvent package settings. |
| HP01–HP10 · 28 historical declarations | [Historical selector](Historical/packet.py) and [declaration register](Historical/endpoints.json). Each package selects its own module providers, toolchain and Mathlib revision through the [Batch 71 import graphs](../BATCH_71_IMPORT_CLOSURE.json). |
| SP01–SP79 · native Spine | [Spine selectors and source graph](Spine/). All 79 checks share 14 project modules. |
| PR01–PR06 · planned source roots | [Source selectors and pinned contexts](PlannedRoots/). Includes Emperor, Euclidean FDSN, OpenAI and the historical small-data route. |
| PO01–PO09 · additional project owners | [Project selectors and pinned contexts](ProjectOwners/). Includes Ising, Ehrenfest, QFB and the Hilbert resolvent. |

The [curated declaration register](../BATCH_74_ENDPOINT_COVERAGE.json) maps every selector to its defining source and collects the supporting declarations for each bridge. Eight Mathlib references are recorded at their upstream revision.

The [Batch 72 source register](../BATCH_72_IMPORT_CLOSURE.json) records the 31 AHVRPNT additions, their origin and the upstream donor edit. The union of the 36 declaration import graphs reaches 929 project modules. Two owner modules cover this union, `AHVRPNT` and `AHVRPrimeMoments`.

To list the historical selector IDs from the repository root, run the source-only command below.

```sh
python3 LeanCutout/CompilePackets/Historical/packet.py list
```

Source closure and package preparation are static results. A build or theorem audit needs a separate receipt from an authorized worker at the tested revision.
