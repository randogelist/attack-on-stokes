# Continuous integration on WSL-Leaner

**WSL-Leaner is the primary target for project CI.** Use the Debian WSL2 distribution named `Leaner` on the Windows host’s E: drive for source checks, import inspection and package preparation. A routine check ends with its result on WSL. If the pool is unavailable, report the check as pending. There is no automatic handoff to Netcup.

Continuous integration (CI) is the practice of checking changes as they are integrated. GitHub Actions schedules workflow jobs and records their results. A self-hosted runner in WSL connects outbound to GitHub over HTTPS, accepts a matching job and runs its steps. The verified shell workflow runs Bash directly in Debian and uses no Docker job container. [GitHub Actions concepts](https://docs.github.com/en/actions/get-started/understand-github-actions) · [Self-hosted runner communication](https://docs.github.com/en/actions/reference/runners/self-hosted-runners#communication)

## How jobs reach E:

The 12 runners are registered to the private repository `randogelist/test`. A workflow there selects the pool label `leaner-e` and a slot label such as `leaner-e-05`. Slot 01 is named `Leaner`. Slots 02–12 are `Leaner-02` through `Leaner-12`.

On 2 December 2026 a single push to a routing-test branch assigned jobs to all 12 slots. Their shell steps overlapped for 119 seconds. Every slot checked Linux x86-64, ext4 and read access to the Lean 4.33.0 installation. This was a shell-only routing test. [12-job run](https://github.com/randogelist/test/actions/runs/46830966324) · [Exact workflow and labels](https://github.com/randogelist/test/blob/66d1d5d58ee2fbf1310ea3f338920e24a0174f15/.github/workflows/leaner-e-routing-test.yml)

**Project integration is pending.** A push to `attack-on-stokes/main` does not currently start those WSL jobs. Runner labels are scoped by repository access. The intended integration is for a trusted workflow in `randogelist/test` to take an exact `attack-on-stokes` commit, check out that revision and report each package result against it. [Installed project workflows](../.github/workflows/)

To inspect availability now, use a GitHub CLI session with runner-list access to the private repository. The command prints each runner’s name, connection status and busy flag.

```sh
gh api --paginate repos/randogelist/test/actions/runners --jq '.runners[] | [.name, .status, .busy] | @tsv'
```

## Source checks and shared cache

From a project checkout inside `Leaner`, inspect the bridge schedule with the following command. The Python runner can also prepare source packets. Its `--jobs` setting controls processes in one checkout. GitHub assigns a separate job to each requested runner slot. [Bridge preparation guide](../parallel-bridge-workflow/README.md) · [Static import records for the ten historical packages](../LeanCutout/BATCH_71_IMPORT_CLOSURE.json)

```sh
python3 parallel-bridge-workflow/run.py --list
```

The cache setup on E: verified that all 12 runner accounts could read a sample created by slot 01 and had write permission on it. The shared cache lives under `/var/cache/leaner-e-attack-on-stokes/<Lean version>/<Mathlib revision>`. After checkout, the project’s composite action selects that directory from the package foundation and exports `LAKE_ARTIFACT_CACHE=true`, `LAKE_RESTORE_ARTIFACTS=true` and `LAKE_CACHE_DIR` for later job steps. The routing test did not produce or restore a compiled artifact. [Cache setup and access check](leaner-e/prepare-cache.sh) · [Cache action](../.github/actions/leaner-cached/action.yml)

## Lean execution

The intended build target is native, cached Lean on WSL-Leaner. Activating that stage requires an explicit change to the project’s Netcup-only Lean execution rule and a workflow that can reach the private pool. Until then, WSL checks report static results and package builds on WSL remain pending.

For an explicitly requested work test of the registered GGH spine, the existing GitHub Actions relay submits the exact revision to the authorized Netcup worker. Its receipt identifies the modules and endpoints tested at that revision. This separate workflow covers the registered spine only. [Netcup work-test procedure](netcup/README.md) · [Retained evidence](../docs/FORMALIZATION.md)
