# Native E: CI workflow

**Operational contract — shared by `randogelist/test/main` and
`randogelist/attack-on-stokes/main`.**

## 1. Authority and scope

The private `randogelist/test` repository is the sole scheduler-facing
repository for new work on the E: Leaner pool. The research repository
publishes sources, not a second runner pool. The operator assigns the worker
and target before compilation. A source publication, inspection assignment,
or provider synchronization is not compiler authorization.

Provider: [workflows-paradise](https://github.com/randogelist/workflows-paradise/tree/286f544daf68c3dbb0aba5f3493f105d92157d78)
(observed revision, NOTE-0051; not a new consumer pin).
This document specifies the implemented CI work-check route and local diagnostic
extension, not adoption of the provider's proposed production coordinator.
The provider's dual-compiler strict/soft-A registration, success-lock,
certification and publication protocol remains separate. No signed readiness,
production deployment or provider-pin adoption is claimed.

## 2. Execution boundary

| Component | Contract |
|---|---|
| Source repository | `randogelist/attack-on-stokes` (or another explicitly assigned consumer) |
| Submission | Immutable request added to private `randogelist/test/main` |
| Scheduler | [unified-leaner.yml](https://github.com/randogelist/test/blob/main/.github/workflows/unified-leaner.yml) |
| Build controller | [ci/build_package.py](https://github.com/randogelist/test/blob/main/ci/build_package.py) |
| Host | Windows, `E:\WSL\Leaner`, native Debian WSL2, ext4, systemd |
| Workers | Leaner / Leaner-02 through Leaner-12, labels leaner-e and leaner-e-01 through leaner-e-12 |
| Capacity | 12 slots; one job per registered runner; LEAN_NUM_THREADS=16 per job (192 configured thread slots, not a physical CPU count) |
| Swap | 256 GiB native swap reported by operator; NVMe backing operator-configured |
| Foundation | Package-specific exact installed Lean release and locked dependencies |
| Current QFA foundation | Lean 4.33.0; Mathlib db584cd6d46c92f209a44c0f1c829460d327499d |
| Persistent toolchains | /opt/lean/toolchains/lean-VERSION-linux |
| Native cache | /var/cache/leaner-e-attack-on-stokes |
| Native diagnostics | /var/lib/leaner-ci-diagnostics |
| Fallback | None |

No new RAM-based concurrency cap. Swap capacity does not guarantee
constant throughput or immunity from resource failures. Never run Lean, Lake
or kernel audits in the assistant workspace, GitHub-hosted runners, Netcup
or Docker. Hosted GitHub steps may perform request validation and scheduling
only, or other non-Lean administrative work. The runner pool's registration
and access-control configuration must continue to be restricted to Test;
repository documents alone do not independently verify account administration.

## 3. Submission

Publish the source revision, then add a fresh file
`requests/<unique-request-id>.json` on Test main. Each request contains
exactly these five string fields (illustrative pinned QFA example):

```json
{
  "repository": "randogelist/attack-on-stokes",
  "commit": "81ee01c3d945231e6afd193cea6bfef375bd74c5",
  "package": "PriorityBase/CanonicalIdentities",
  "target": "+XRegular.QFAQualitativeRestart:leanArts",
  "worker": "leaner-e-01"
}
```

The example is not a new submission or standing authorization.
Never overwrite a published request. Correction or retry requires a new
request ID and an explicit source/target binding. Publish independent
requests in a single push when parallel execution is desired. The planner
validates newly added requests (maximum 256 per push); no automatic
compilation is triggered merely by a research main push. Job pickup order
is not guaranteed; fail-fast is false. The private source read token, if
needed, is configured out of band and does not enter the compiler environment.

The workflow checks the exact source checkout and worker identity, native
WSL2 architecture, filesystem and persistent pinned toolchain/dependencies.
Run the package's named Lake target in a private writable checkout.
The ordinary build budget is six hours; the isolated cancellation fixture
has a two-minute build-step timeout.

## 4. Cache and cancellation

Probe compatible native cache outputs with rebuilding disabled. Exit 0
with a matching restored receipt means reuse succeeded. Probe exit 3 is
an expected stale or missing target, not a failed theorem. Other errors
must be preserved as diagnostics. Build unresolved targets using the slot's
private writable output/cache path; keep compatible dependencies on E:.
The controller separates foreign hardlinked outputs where necessary, without
changing shared cache ownership or permissions. Do not mix incompatible
toolchains or dependency revisions. Current cache probes can visit several
compatible slot caches; a faster global cache index is not yet asserted.

Each native compilation has a separate process group, supervised using the
controller-owned lifetime pipe. Cancellation signals and controller death
trigger request-local cleanup; the compiler's real exit is recorded.
The independent root systemd service `leaner-ci-orphan-reaper.service` is
a fail-closed backstop for an exact marked native lease, not a global process
killer. No automatic job resubmission. Never use global kill-by-name to stop
one request. Do not claim emergency reaper intervention without evidence.

Keep compiled binaries, cache and diagnostic data on E:. No GitHub Actions
artifact uploads or remote cache uploads. An ordinary successful build is not
binary publication, database admission or final certification.

## 5. State and diagnostics

| State | Required observation |
|---|---|
| SUBMITTED | Immutable request publication acknowledged |
| QUEUED | Matching scheduler acknowledgment; not inferred from publication |
| PREPARING_OR_TRANSITION | Matching live native controller |
| RUNNING | Matching native compiler process and request-bound controller |
| FINISHED | Matching terminal receipt with actual exit code and phase |
| UNKNOWN | Missing, stale, unbound or unavailable observation |

State inspection does not start/restart a build. No CI/GitHub polling.
Use the local OS-authenticated reader on the authorized host for one-shot
native observations; a separately requested GitHub log/status read is not
a background polling loop. The local reader is not a connected authenticated
remote assistant API. Do not claim direct remote access is installed.

PowerShell — native overview:

```powershell
$r = wsl.exe -d Leaner -u root --exec python3 -I -B /usr/local/lib/leaner-ci/native_diagnostics.py overview | ConvertFrom-Json
$r.slots | Where-Object { $_.record } | Select-Object @{N="Worker";E={$_.record.runner_name}},state,exit_code,phase,@{N="Target";E={$_.record.target}} | Format-Table -AutoSize
```

Request-specific status/logs:

```powershell
wsl.exe -d Leaner -u root --exec python3 -I -B /usr/local/lib/leaner-ci/native_diagnostics.py status --slot 02 --request REQUEST --run RUN --attempt 1
wsl.exe -d Leaner -u root --exec python3 -I -B /usr/local/lib/leaner-ci/native_diagnostics.py logs --slot 02 --request REQUEST --run RUN --attempt 1
```

Replace placeholders with the actual request binding. The local store
retains binding.json, events.jsonl and compiler.log for slot/request/run-attempt.
Log reads return a bounded tail. Lake may buffer individual Lean diagnostics;
do not infer pre-elaboration-completion visibility merely from the live store.
An explicit, separately authorized cancellation can use the reader's
`cancel` command with the same binding and full source commit. The returned
cancellation request is not termination confirmation. Force cancellation
requires explicit authorization. This path remains separately unverified.

[Native diagnostics specification and installation](https://github.com/randogelist/test/blob/5fb2b483aef777c034b8d8d726c603acff829782/ci/NATIVE_DIAGNOSTICS.md)
· [Cancellation safeguards](https://github.com/randogelist/test/blob/main/ci/COMPILER_CANCELLATION.md)

## 6. Verified operational evidence

| Check | Evidence |
|---|---|
| 12-worker / 24-job regression | [Run 47291492442](https://github.com/randogelist/test/actions/runs/47291492442): 16 successful, 4 expected Lean errors, 4 timed cancellations; all 12 slots participated |
| Native cache restoration | Four matching restored receipts in the 24-job regression |
| Cross-worker cache | [Run 46839246982](https://github.com/randogelist/test/actions/runs/46839246982): slot 01 producer, slot 05 consumer, two restored modules and downstream import check |
| Cancellation cleanup | Four matching compiler-leader-reaped receipts, compiler exit -15, controller exit 130; operator's later inspection found no residual load-test fixture compilers |
| Local diagnostics | [Run 47294322038](https://github.com/randogelist/test/actions/runs/47294322038) and operator's native records: RUNNING observed, compiler output recovered, expected terminal exits 0 / 1 / 130 |
| Real mathematical workload | [QFA12 request publication](https://github.com/randogelist/test/commit/b626e060732c2d7596049af9b30ddbb312ca94d0); twelve pinned requests submitted, results unverified in this specification |

Evidence above is restricted to its original target, source and run/attempt.
Fixture throughput is not a heavy mathematical RAM/IO stress guarantee.
The new diagnostic command's explicit cancellation and remote authenticated
assistant access remain unverified. No new proof claim follows from this
document or from the successful infrastructure tests.

## 7. Research work and certification

Preserve the current research goal and explicit branch assignment. Use
native compiler diagnostics to make scoped source corrections and submit
a fresh immutable request when authorized. Never infer A-tier proof status
or emit a closure sign from queue state, infrastructure success, a cache hit,
or an unrelated build. A native work pass must match its exact theorem/module
and source. A conditional receiving theorem remains conditional. Final
theorem certification, axiom checks, production dual-compiler success-lock,
database admission and publication are distinct gates.

The old attack-on-stokes direct `leaner-stokes` certification workflow is
historical; retain its receipts and code. Its separate warm-replay/digest
procedure is not authorized by the unified build workflow. Do not execute
explicit hashing without separate authorization. Migration of that final
certification procedure to Test is a separate task, not implicit here.

No provider pin, research theorem, branch goal, or evidence classification
is changed by recording this shared operational contract.
