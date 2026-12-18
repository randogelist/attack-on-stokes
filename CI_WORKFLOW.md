# MMSM native work-check contract

**Role:** conditional operational input for compilation, native diagnostics, or
evidence handling. Routine MMSM reparsing does not require this file.

The project goal is defined by [`PROJECT_GOAL.txt`](PROJECT_GOAL.txt). The
machine-readable operational authority is [`ci/workflow.json`](ci/workflow.json).
The private `randogelist/test/main` repository is the sole scheduler-facing
route for new Lean work; this research repository publishes source only.

For the foundational A-Tier batch, the lightweight request-planning job on the
private scheduler is routed to `leaner-e-01`. It performs Python request
validation and selection only; each immutable request still binds its own
native build to the explicitly assigned worker and exact source commit.

## Exact MMSM target

The consolidated B-Tier source package is:

```text
package: B-Tier-Lean-Tree-Mirror
default Lake target: BTierLeanTreeMirror
source: B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean
capstone: BTierLeanTreeMirror.MMSM.MMSM_of_routes
```

This identifies the logical all-cell assembly. It does not supply the native
Gaussian, soundness, window, or action providers required by the theorem. A
provider-specific work request may name another exact package and target, but
must remain bound to the current MMSM goal and its declared scope.

## Authorization and execution boundary

- Lean execution requires an explicit user assignment of the exact source,
  package, target, and native worker. Inspection or publication is not compiler
  authorization.
- Work runs only in the native Debian WSL2 distribution `Leaner` stored under
  `E:\WSL`, on the explicitly assigned `leaner-e` worker.
- The worker must use a persistent pinned Lean installation and a compatible
  dependency cache on E:.
- Never run Lean, Lake, or kernel audits in the assistant workspace,
  GitHub-hosted runners, Netcup, or Docker. There is no fallback route.
- Compiled outputs and compatible cache remain on E:. GitHub artifact and cache
  uploads are disabled.

## Immutable submission

A compile request is a new immutable file on private `randogelist/test/main`
containing exactly:

```text
repository
commit
package
target
worker
```

The request must bind one published source commit to one package, one target,
and one explicitly assigned worker. Never overwrite or reuse a request; a
correction or retry requires a fresh request identity.

Publication acknowledgement establishes only `SUBMITTED`. The remaining states
require matching request-bound observations:

```text
SUBMITTED -> QUEUED -> PREPARING_OR_TRANSITION -> RUNNING -> FINISHED
```

A missing, stale, or mismatched observation is `UNKNOWN`. Reading status never
starts or restarts work. Do not poll CI or GitHub.

## Result and evidence boundary

A native result is meaningful only for its exact request binding: source
commit, package, target, worker, run, and attempt. Exit zero may establish a
scoped native work pass; it does not establish the MMSM theorem, any provider
outside that target, or a stronger evidence stage.

```text
prepared source
  -> native work pass
  -> final certification
  -> database admission
  -> authorized publication
```

These stages remain distinct. Do not perform explicit hashing without separate
authorization. Queue state, cache reuse, infrastructure success, or unrelated
compilation cannot promote theorem evidence.

## Provider observation

The currently observed workflow provider is
`randogelist/workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78`.
It targets WSL-Leaner on E:, retires Netcup dispatch, forbids local Lean/Lake
execution, and provides no fallback. This is a read-only observation, not a
provider-pin adoption, runtime connection, project-goal change, or evidence
promotion.

The expanded historical operational guide remains at
`ci/archive/CI_WORKFLOW_2026-12-04.md`.

## Separate scoped ZETA7 migration pilot (worker 07)

This addendum concerns only the independently authorized ZETA7 migration work. It does not modify the MMSM project goal or its execution and evidence requirements.

The operator assigned `leaner-e-07` to ZETA7 remote source migration,
static regression, contraction and native compilation. The new `z7mig-`
request prefix is limited to `randogelist/attack-on-stokes` and that worker.
It extends the existing five-field immutable request format, without a new
runner service, remote shell, port, credential, provider pin or scheduler.

- `z7mig-static-<id>`: package `zeta7-migration-bundle`, exact profile
  module target; run pinned Python tests, optional C header scanner test,
  graph collection and source readback. Never execute Lean or Lake.
- `z7mig-build-<id>`: same package and exact profile target; first stage
  the exact source/recipe, retain a byte-verified source bundle, copy it
  into the private checkout and revalidate the exact request/run/attempt
  binding before the normal supervised native compiler controller.
- `z7mig-core-<id>`: package `native-kernel`, named
  `+Zeta7Native[.MODULE]:leanArts` target; existing native build route.

Allowed bundle targets are `+SelfContainedZeta7:leanArts` and the three
named `Zeta7Spine.SeriesIsolation` closure, identification and standard
adapter modules ending in `_uncompiled:leanArts`. The current recipe
is the tracked `native-kernel/zeta7-remote-recipe_uncompiled.json` in
the exact requested source commit. A future source revision may change
that recipe; the scheduler does not accept a free command or recipe path.
One new migration request per push, no mixed batch or automatic retry.
The ordinary runner serializes jobs on its one assigned slot.

Static source checkout uses full history to resolve the recipe's exact
reviewed baseline commits. Source staging retains request/run-attempt
binding, logs, bundle and static receipt under worker-07's E-backed home:
`~/.local/share/leaner-zeta7-migration/<request>/<run>-<attempt>/`.
A static-stage completion is not a Lean work pass. The generated build
package is outside the original source package, and its files are
byte-compared against the retained source bundle before invoking the
existing compiler controller. Its persistent cache is isolated by exact
existing vendored-source tree and foundation configuration object IDs
and the pinned Lean version. The first compatible cache may be cold;
subsequent matching work reuses it. No explicit hashing, broad foreign
cache probing, remote download cache, fallback or service change.
Only the generated build route uses offline Lake; the core route
retains the established ordinary controller behavior.

Static diagnostics appear in ordinary request-bound GitHub job logs and
the E-local receipt. Compiler diagnostics remain in the existing native
diagnostic store. There is no direct authenticated assistant endpoint
and no polling. A missing result remains UNKNOWN; no automatic retry
or proof certification follows. The integration source requires a
matching native smoke receipt before claiming operational readiness.
