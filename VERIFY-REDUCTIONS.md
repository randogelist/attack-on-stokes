# Check a local AHVRPNT reduction

Run the commands below from `/var/tmp/ahvrpnt-reduced` on Leaner as `leaner-e-02`. This workspace uses the release's Lean 4.33.0 toolchain and its pinned external Lake package cache.

At the start of the timed run A01 reached 140,295 project lines in 924 sources. It now reaches 6,360 lines in 59 sources. The all-selector release went from 140,785 to 122,495 project lines. Including all pinned external Lean packages, its source reach went from 2,496,769 to 1,832,845 lines. The built-in toolchain is excluded from these counts.

Across all tracked package sources the edits added 6,240 Lean lines and removed 6,441. The physical tree went from 141,195 to 140,994 lines and from 967 to 1,024 Lean files.

## Rebuild one selector

```sh
./build-local AHVRPNTChecks.A30
./build-local --no-build AHVRPNTChecks.A30
```

The first command asks Lake for that module's Lean artifacts. Lake checks input hashes and recompiles changed dependencies. The second command fails if the target needs work. In the logs, `Built` identifies an actual compilation. The job total also includes cached dependencies.

To iterate on a proof before checking its callers, name its owner directly. In the clean A01 workspace the first command compiled one module in 6.71 seconds. The second compiled the three remaining callers in 12.02 seconds.

```sh
./build-local AHVRPrimeWindowCount
./check-affected AHVRPrimeWindowCount
```

## Check the release selectors reached by an edit

```sh
./check-affected --list AHVRPrimeLocalPoles
./check-affected AHVRPrimeLocalPoles
./check-affected --list Main
```

A path to an edited Lean source also works. The helper reads current imports using Lean's parser. For a removed import, pass the module whose import line you edited. For compact GRH's `Main`, the affected release selectors are A21, A27, A28 and PriorityBase.

## Replay the headline proof from source

Choose a destination that does not exist. The export copies the source closure, package configuration and build helpers and links the pinned external package cache. The destination starts with zero project Lean artifacts.

```sh
./export-local /var/tmp/ahvrpnt-a01-replay AHVRPNTChecks.A01
/var/tmp/ahvrpnt-a01-replay/build-local AHVRPNTChecks.A01
/var/tmp/ahvrpnt-a01-replay/build-local --no-build AHVRPNTChecks.A01
```

## Recorded replays

The final A01 source-only replay is in `final-a01-clean-replay.log`. It compiled all 59 project sources in 149.86 seconds and the warm check took 1.92 seconds.

The combined release and PriorityBase replay is in `final-release-source.log`. The export contained 920 project sources. It reused 794 compiled compact GRH sources and compiled the other 126 in 124.08 seconds. The warm check took 4.94 seconds.

An edit to the private injectivity proof in `AHVRPrimeLocalPoles` rebuilt seven modules in 15.51 seconds. The source restoration rebuilt the same seven in 14.30 seconds. The receipts are `final-principal-local-edit.log` and `final-principal-local-restore.log`. Both runs used `./check-affected AHVRPrimeLocalPoles` in the exported release workspace.

An edit to the headline reciprocal-window proof rebuilt four modules in 19.77 seconds. Reproduce the check with `./check-affected AHVRPrimeWindowCount`. The four were `AHVRPrimeWindowCount`, `AHVRPrimeTruncatedImport`, `AHVRPNT` and `AHVRPNTChecks.A01`. Its compilation receipts are `final-headline-local-edit.log` and `final-headline-local-restore.log`.

## Verify the release and inspect its size

```sh
./build-local --no-build AHVRPNTChecks AHVRPNTChecks.PriorityBase
./audit-endpoints
./measure-closures
./measure-mathlib
./measure-source-volume
./audit-changed --all-noncompact
./audit-compact-axioms
./verify-archive-apply
```

`goal-closures.tsv` compares the original release, the start of the timed reduction and the finished workspace. Local line counts include comments, blank lines and each selector's own source. Imported module counts omit the selector itself and the built-in Lean toolchain. The individual selector rows overlap. The release row counts their union. PriorityBase is a separate certification wrapper. `goal-mathlib.tsv` records Mathlib and total external source reach at goal start and in both native builds. `goal-rebuilds.tsv` lists actual compilation events by receipt.

`combined-reductions.patch` applies to the AHVRPNT sources in the local release checkout at commit `4a8238d`. `goal-reductions.patch` starts from the local tree at the beginning of the timed goal. Both contain source and package registration changes. The proof checks and measurement scripts live alongside the patches in this workspace.

The compatibility audit in `final-public-api.log` also compares exact generated names and axiom lists. Its strict comparison flags two generated matcher names and a factorial nonzero proof that uses fewer axioms. The full compact-GRH comparison accounts for all 13 renamed compiler-generated matchers and their replacement types. Its independent replay instructions are in `/var/tmp/ahvr-tree-compact-reduction/COMPACT-AUDIT.md`. The endpoint audit checks all 37 released declarations against the original native artifacts.

The full noncompact comparison checked all 2,189 original public names across 173 modules, including declaration types, definition bodies and axiom lists. The independent all-compact axiom comparison checked 19,214 declarations. Of these, 19,213 use exactly their old axiom sets and the factorial nonzero instance uses fewer.

The `goal-proof-owners.tsv` inventory follows `ConstantInfo.getUsedConstantsAsSet` from the headline theorem through local declarations in the isolated A01 import environment. The proof and its statement reference declarations from each of its 58 imported local modules. The 59th source file is the selector itself.
