# GGH Netcup accelerated work-test runner

Use WSL-Leaner for routine project CI. This guide covers the separate Netcup work test for the registered GGH spine. The retained run at `bf74ecb` compiled 15 modules and audited 44 designated endpoints. The receipt is bound to that source revision. [Primary CI guide](../README.md) · [Recorded work pass](../../evidence/netcup/46620944769.json)

The observed workflow provider was `b98c3977bab14e9e0eaaa5de3a8a1bb664fcf555`. The project has no adopted provider pin.

## Acceleration and isolated lifecycle

Reuse the exact complete Test02 foundation image, recorded in policy.json:
Lean 4.33.0, Mathlib db584cd6d46c92f209a44c0f1c829460d327499d, captured
direct-Lean environment of the earlier Mathlib-perf profile.
The GGH spine uses specific Mathlib modules from the complete foundation image.
No Lake update, dependency build, cache hydration, or host Lean fallback.
If the image or environment is missing/incompatible, stop.

Each branch has one retained container and branch-local compiled output.
Unchanged topological prefixes are reused only when source and binary
inventory matches. The first changed/damaged module and all later modules
are rebuilt. Failed attempts retain source/logs, invalidate the reuse record.
Initially one active compiler slot, 6 GiB container limit, two CPUs,
4096 MiB Lean heap, MemAvailable >= 7 GiB admission. Measure before expanding
parallelism. Idle containers are stopped after each job; the build cache
remains. Stopping is not retirement. No GGH speedup measured yet.

## One-time root SSH setup

Fetch the reviewed exact consumer revision; inspect code before executing.
Run bash ci/netcup/preflight.sh (read-only), then bash ci/netcup/install.sh
if the exact image is present. The separate root-managed service controls
only isolated GGH containers. The dedicated ggh-relay account must have no
Docker-group membership, broad sudo/root-admin token or other runner credentials.
Unix socket peer UID authentication; only health/submit/status/artifact.
Broker fetches only the fixed public repository and exact current branch head,
main or bridge/Bnn (optional lowercase suffix), and fixed approved module paths.
No repository shell scripts run as root. Compiler containers have no network,
credentials, Docker socket or writable source/dependency mount.

Run bash ci/netcup/register-runner.sh to install/register the separate relay.
It uses the exact official runner release v2.338.2 (checksum from the official
release) and the dedicated ggh-relay account. Obtain a fresh token at
https://github.com/randogelist/attack-on-stokes/settings/actions/runners/new
and enter it only at the runner's interactive prompt. No existing runner
installation or credentials are copied. The separate ggh-actions-relay.service
runs as ggh-relay. Do not expose this public repository's runner to PR workflows.
Use manual dispatch on `main` or an eligible `bridge/B*` branch for an explicit work test. A push must touch `GGH.lean`, `Spine/**` or `ci/netcup/work-test-request.json`. On `main` the head commit message must also include `[netcup-audit]` for the relay job to run. Qualifying bridge pushes default to fast mode. [Workflow and trigger filters](../../.github/workflows/netcup-spine.yml)

## Work-test evidence

Manual audit on main: Actions -> "[GGH][NETCUP][WARMBASE] Spine work test"
-> Run workflow -> audit. Fast mode checks changed modules plus downstream
modules. Audit mode imports `Spine.Main` and checks each designated theorem’s name, kind and allowed transitive axioms. It records the actual types. The current policy lists 44 designated endpoints across 15 modules. [Work-test policy](policy.json)
This is a work test, not exact production theorem-type certification.
Host retains requests, logs, source and audit artifacts. Relay verifies
matching request and binary archive SHA256 before GitHub artifact upload.
FAST_COMPILE_PASS and NETCUP_WORK_PASS are different from NETCUP_FINAL_PASS
and certified publication. No _unconditional branch creation.
Root-approved policy must be explicitly revised before adding/removing
audited modules/endpoints or changing import headers; submitted repository
manifest cannot change it. The source toolchain and endpoint registry must
match the installed policy. The complete invalidated suffix is removed from
the owned output overlay before recompiling. A failed or unexpected output
inventory blocks reuse. These are conservative work-test checks, not a
production Lean parser or certificate verifier.

## Closed-bridge retirement

Root-only: python3 -I /opt/ggh-warmbase/worker.py retire bridge/B04 EXACT_SOURCE_COMMIT

Fail-closed until /etc/ggh-warmbase/verify-terminal is installed by the
trusted coordinator. No such verifier is supplied: provider production runtime
is not implemented. Required output is a verified terminal signal
(SUCCESS_SNAP or SOFT_SNAP), exact repository/branch/commit/container ID and
theorem, verified signature, final certificate, database admission,
publication/binary readback, lease release, exact target binding and retained
certified archive. The current remote bridge head must match. A separate local matching
audit/archive is required. The verifier is not a user-editable GitHub JSON flag.
Never substitute a compiler pass, stale branch receipt or dummy test.
Under exclusive worker lock and exact container identity, stop status must
already be confirmed. Records approval durably, deletes only that container
by ID without -f/-v, verifies absence and marks branch retired. Main cannot
be retired. Shared image, caches, workspace, logs and receipts are preserved.
An automatic coordinator invocation can be enabled only after a real terminal
verifier is installed and tested. No existing container is removed by setup.

## Baseline work-test and narrow-import upgrade

Run 46596169574 reached Lean and failed in GGH. Run 46596419527 preserved
the diagnostic: Lean interpreter memory_exception (4096 MiB threshold).
The failure relay now retains the worker receipt on GitHub. The complete
Mathlib image remains pinned, but project source no longer imports the
umbrella Mathlib module. The root-owned import policy explicitly enumerates
narrow external modules and the owned DAG. The amended candidate adds
eight endpoints (31 total) and four modules (13 total).
Run ci/netcup/upgrade-narrow-spine.sh from the reviewed exact new commit in
the Netcup root shell, only while idle. It compares old installed bytes,
preserves old files in a backup, installs the new reviewed policy and relay,
and restarts only ggh-warmbase.service. The GitHub relay registration,
foundation, receipts, retained build caches and existing containers are
preserved. The main push dispatch requires an explicit [netcup-audit] commit
marker or manual workflow_dispatch. No execution occurs during upgrade.

## Representation/retraction policy extension

The new 15-module/44-endpoint policy extends the deployed 13-module/31-endpoint
policy without changing worker code, relay code, memory bounds, external import
allowlist, foundation or retirement rules. Run
`ci/netcup/upgrade-representation-spine.sh` from the exact reviewed commit on
the authorized Netcup root shell while idle. It compares old installed bytes,
checks the manifest extension, backs up the old policy, and restarts only
the existing worker service. No Lean execution during installation.
Dispatch an audit only after GGH_REPRESENTATION_POLICY_READY (or ALREADY_READY).
