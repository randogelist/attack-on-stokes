# Native endpoint checks

All 73 selectors use Lean sources tracked in this checkout. Each selector imports the module that defines its declaration and issues a qualified `#check`. The selectors can be checked independently on their pinned foundation.

| Selection | Source and package binding |
|---|---|
| FG01–FG08 · periodic FDSN | [Periodic selector](PeriodicFDSN/packet.py) and [declaration register](PeriodicFDSN/endpoints.json). Select one declaration or use `all` for the eight checks sharing a 263-module project graph. |
| BA01–BA05 · bridge anchors | [Bridge selector](BridgeAnchors/packet.py) and [declaration register](BridgeAnchors/endpoints.json). BA01–BA02 use the pinned Methboke foundation. BA03–BA05 use the pinned Euler foundation. The [Batch 73 source register](../BATCH_73_IMPORT_CLOSURE.json) covers both graphs. |
| A01–A36 · AHVRPNT v12 | [Native Lake workspace](AHVRPNT/) and [declaration register](AHVRPNT/endpoints.json). The default target checks all 36 declarations. The root workspace keeps the AHVR, compact GRH, HVR Three and HVR Resolvent package settings. |
| HP01–HP10 · 24 historical declarations | [Historical selector](Historical/packet.py) and [declaration register](Historical/endpoints.json). Each package selects its own module providers, toolchain and Mathlib revision through the [Batch 71 import graphs](../BATCH_71_IMPORT_CLOSURE.json). |

The [Batch 72 source register](../BATCH_72_IMPORT_CLOSURE.json) records the 31 AHVRPNT additions, their origin and the upstream donor edit. The union of the 36 declaration import graphs reaches 929 project modules. Two owner modules cover this union, `AHVRPNT` and `AHVRPrimeMoments`.

To list the historical selector IDs from the repository root, run the source-only command below.

```sh
python3 LeanCutout/CompilePackets/Historical/packet.py list
```

Source closure and package preparation are static results. A build or theorem audit needs a separate receipt from an authorized worker at the tested revision.
