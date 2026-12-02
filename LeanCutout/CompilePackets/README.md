# Native endpoint checks

All 187 selectors use Lean sources tracked in this checkout. Each selector imports the module that defines its declaration and issues a qualified `#check`. The selectors can be checked independently on their pinned foundation.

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
