# Continuous integration on WSL-Leaner

**WSL-Leaner on E: is the project’s only CI runner target.** Use the Debian WSL2 distribution named `Leaner` for source checks, import inspection and package preparation. The project targets this same native environment for cached package builds. If the private pool is unavailable, leave the job pending. [Runner configuration](environment.json)

Continuous integration (CI) is the practice of checking changes as they are integrated. GitHub Actions schedules workflow jobs and records their results. A self-hosted runner in WSL connects outbound to GitHub over HTTPS, accepts a matching job and runs its steps. The verified shell workflow runs Bash directly in Debian and uses no Docker job container. [GitHub Actions concepts](https://docs.github.com/en/actions/get-started/understand-github-actions) · [Self-hosted runner communication](https://docs.github.com/en/actions/reference/runners/self-hosted-runners#communication)

## How jobs reach E:

The 12 runners are registered to the private repository `randogelist/test`. A workflow there selects the pool label `leaner-e` and a slot label such as `leaner-e-05`. Slot 01 is named `Leaner`. Slots 02–12 are `Leaner-02` through `Leaner-12`.

On 2 December 2026 a single push to a routing-test branch assigned jobs to all 12 slots. Their shell steps overlapped for 119 seconds. Every slot checked Linux x86-64, ext4 and read access to the Lean 4.33.0 installation. This was a shell-only routing test. [12-job run](https://github.com/randogelist/test/actions/runs/46830966324) · [Exact workflow and labels](https://github.com/randogelist/test/blob/66d1d5d58ee2fbf1310ea3f338920e24a0174f15/.github/workflows/leaner-e-routing-test.yml)

**Project push integration is pending.** The private pool accepts jobs from `randogelist/test`. A push to `attack-on-stokes/main` currently schedules zero runner jobs. The intended project workflow in the private repository takes an exact `attack-on-stokes` revision and reports results against it. Existing private probes establish connectivity and cache reuse. [12-slot workflow](https://github.com/randogelist/test/blob/66d1d5d58ee2fbf1310ea3f338920e24a0174f15/.github/workflows/leaner-e-routing-test.yml)

To inspect availability now, use a GitHub CLI session with runner-list access to the private repository. The command prints each runner’s name, connection status and busy flag.

```sh
gh api --paginate repos/randogelist/test/actions/runners --jq '.runners[] | [.name, .status, .busy] | @tsv'
```

## Source checks and shared cache

From a project checkout inside `Leaner`, inspect the bridge schedule with the following command. The Python runner can also prepare source packets. Its `--jobs` setting controls processes in one checkout. GitHub assigns a separate job to each requested runner slot. [Bridge preparation guide](../parallel-bridge-workflow/README.md) · [Static import records for the ten historical packages](../LeanCutout/BATCH_71_IMPORT_CLOSURE.json)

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

These settings describe the package build target. Scheduling project Lean, Lake or kernel work on E: still requires explicit execution authorization. Static import closure, a successful cache restore and an audited theorem each have separate evidence. Historical Netcup results remain available with their tested revisions. [Formalization and receipts](../docs/FORMALIZATION.md) · [Retired Netcup configuration](archive/netcup/README.md)
