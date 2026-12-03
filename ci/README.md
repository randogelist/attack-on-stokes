# Continuous integration on WSL-Leaner

**WSL-Leaner on E: is the project’s only CI runner target.** Use the Debian WSL2 distribution named `Leaner` for source checks, import inspection and package preparation. The project targets this same native environment for cached package builds. If the private pool is unavailable, leave the job pending. [Runner configuration](environment.json)

Continuous integration (CI) is the practice of checking changes as they are integrated. GitHub Actions schedules workflow jobs and records their results. A self-hosted runner in WSL connects outbound to GitHub over HTTPS, accepts a matching job and runs its steps. The verified shell workflow runs Bash directly in Debian and uses no Docker job container. [GitHub Actions concepts](https://docs.github.com/en/actions/get-started/understand-github-actions) · [Self-hosted runner communication](https://docs.github.com/en/actions/reference/runners/self-hosted-runners#communication)

## PriorityBase certification

Build each endpoint locally in native `Leaner` with the package's pinned Lean 4.33.0 compiler and Mathlib foundation. Keep one writable build directory per lane. Retain the completed lane, including its source snapshot and `.lake` artifacts, under `/var/lib/leaner-stokes-builds/<full-source-sha>/<lane>`. The certification script checks the lane's recorded exit code, source blobs and dependency revisions before asking Lake for a warm replay with rebuilding disabled. It then imports the endpoint binary and checks its designated declaration.

Dispatch **PriorityBase native certification** in `randogelist/attack-on-stokes` with the endpoint and exact source SHA. The single `leaner-stokes` listener executes the replay and logs the declaration, compiler, Mathlib revision and endpoint artifact digest. Link the successful Actions run from the corresponding PriorityBase row.

The earlier 12-slot pool and its cache probes ran in `randogelist/test`. Those runs remain historical evidence for their tested revisions. [12-slot routing test](https://github.com/randogelist/test/actions/runs/46830966324)

## Native-only import and compilation check

The active package tracks every import and marks each verified caller-level replacement with `!=!`. [Native import register](../endpoints/native-imports/README.md)

Use Python 3.11 or later in Leaner to rebuild selected modules of the active `PriorityBase/CanonicalIdentities` package using only checkout sources and the pinned Lean distribution. Run this from the repository root.

```sh
python3 ci/native_only.py Spine.M01.AddSub Spine.M07.Readout StrongMeasuremanWindowCore StrongMeasuremanNullSets \
  MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.dependencies.ConditionalCore
```

The check resolves module names from the active Lake library declarations, reads their import headers with `lean --deps-json`, and compiles the full local closure in a temporary directory with an isolated `LEAN_PATH`. Each rejected external import reports a source file and the chain from the requested module. The command exits with status 1 if any root fails. Use `--repo PATH` for another checkout or `--lean PATH` for another installation of the pinned compiler. Package certification and theorem axiom audits have separate checks.

To check the published entrypoints themselves, run the following command.

```sh
python3 ci/native_only.py MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.Main \
  MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.ConditionalClosure \
  StrongMeasuremanRegisteredTorus StrongMeasuremanResolvedFieldTail
```

The E1 client check exercises the original set-valued exhaustion and monotonicity statements, mixed set operations, and rewriting through the public module. From `PriorityBase/CanonicalIdentities` run `lake env lean ../../ci/FiniteTraceClient.lean` after building the window and E1 modules.

## Source checks and shared cache

From a project checkout inside `Leaner`, inspect the bridge schedule with the following command. The Python runner can also prepare source packets. Its `--jobs` setting controls processes in one checkout. Keep native endpoint output directories separate during parallel builds. [Bridge preparation guide](../parallel-bridge-workflow/README.md) · [Static import records for the ten historical packages](../LeanCutout/BATCH_71_IMPORT_CLOSURE.json)

```sh
python3 parallel-bridge-workflow/run.py --list
```

The cache setup on E: verified that all 12 runner accounts could read a sample created by slot 01 and had write permission on it. The shared cache lives under `/var/cache/leaner-e-attack-on-stokes/<Lean version>/<Mathlib revision>`. After checkout, the project’s composite action selects that directory from the package foundation and exports `LAKE_ARTIFACT_CACHE=true`, `LAKE_RESTORE_ARTIFACTS=true` and `LAKE_CACHE_DIR` for later job steps. [Cache setup and access check](leaner-e/prepare-cache.sh) · [Cache action](../.github/actions/leaner-cached/action.yml)

## Cached package builds on E:

On 2 December 2026 slot 01 built the two-module `SlotCache` fixture. Slot 05 restored both compiled imports from the shared cache with rebuilding disabled, then checked `Consumer.lean` against them. Both jobs ran natively in WSL under different runner accounts. This verifies cross-slot reuse for the fixture on Lean 4.33.0. Project packages still need their own results. [Producer and consumer jobs](https://github.com/randogelist/test/actions/runs/46839246982) · [Restore log](https://github.com/randogelist/test/actions/runs/46839246982/job/143315445841)

| Optimisation | How to apply it on E: |
| --- | --- |
| Reuse compiled imports | Select the package’s pinned Lean and Mathlib foundation. Let Lake restore matching artifacts into each job’s own checkout. Keep writable build outputs separate between jobs. |
| Build shared prerequisites once | Schedule a producer for each common dependency within a compatible foundation. Start dependent jobs after the producer succeeds. Rebuild stale dependencies and their dependents when inputs change. |
| Parallelise independent packages | Use up to the 12 verified runner slots for independent jobs. Measure memory use and build overlap on E: before choosing a compiler concurrency limit. The 12-slot result measured shell jobs. |
| Verify that a warm build reused artifacts | Start a consumer with a clean build directory, disable rebuilding for the restore check and check a downstream import. Record the source revision, foundation, runner and result for each package. |

These settings describe the package build target. PriorityBase certification uses the local completed build and the pinned Lake environment. Static import closure, a successful cache restore and an audited theorem each have separate evidence. Historical Netcup results remain available with their tested revisions. [Formalization and receipts](../docs/FORMALIZATION.md) · [Retired Netcup configuration](archive/netcup/README.md)
