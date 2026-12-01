# GGH Netcup accelerated work-test runner

Status: PREPARED_NOT_DEPLOYED. Repository-specific work tests, never a production
registration or certified theorem-binary publication. Provider observed at
b98c3977bab14e9e0eaaa5de3a8a1bb664fcf555; no provider pin adopted.
No changes to Test02, Test03, RH-Spine, or other consumers.

## Acceleration and isolated lifecycle

Reuse the exact complete Test02 foundation image, recorded in policy.json:
Lean 4.33.0, Mathlib db584cd6d46c92f209a44c0f1c829460d327499d, captured
direct-Lean environment of the earlier Mathlib-perf profile.
Do not use the Test02 excluded-target dependency copy: GGH imports Mathlib.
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

Register a separate Linux x64 GitHub Actions runner at
https://github.com/randogelist/attack-on-stokes/settings/actions/runners/new .
Use a fresh official runner distribution under /home/ggh-relay/actions-runner,
not an existing runner directory. Execute the displayed registration command
as ggh-relay using its fresh short-lived token with
--name ggh-netcup-01 --labels ggh-netcup-relay --unattended.
Do not paste tokens into chat or Git. Install/start the runner's service
as root in its own directory using ./svc.sh install ggh-relay and ./svc.sh start.
No PR workflows should run on this self-hosted runner. Manual on main;
fast-on-push on bridge/B* only.

## Work-test evidence

Manual audit on main: Actions -> "[GGH][NETCUP][WARMBASE] Spine work test"
-> Run workflow -> audit. Fast mode checks changed modules plus downstream
modules. Audit mode imports Spine.Main and checks all 23 root-approved theorem
names, theorem kind, allowed transitive axioms and records actual types.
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
