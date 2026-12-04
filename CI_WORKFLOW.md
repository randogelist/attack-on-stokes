# Native E: work-check contract

The machine-readable authority is [`ci/workflow.json`](ci/workflow.json). The
private `randogelist/test/main` repository is the sole scheduler-facing route
for new Lean work. This research repository publishes source only.

## Execution boundary

- Host: native Debian WSL2 distribution `Leaner` stored on `E:\WSL`.
- Worker: explicitly assigned `leaner-e` slot with a persistent pinned Lean
  installation and compatible dependency cache on E:.
- No fallback: never execute Lean, Lake, or kernel audits in the assistant
  workspace, GitHub-hosted runners, Netcup, or Docker.
- Compiled outputs and compatible cache remain on E:. GitHub artifact and cache
  uploads are disabled.

## Submission

A compile request is an immutable file on private `randogelist/test/main`
bound to exactly one repository commit, package, target, and assigned worker.
Publication acknowledgement means only `SUBMITTED`; queue, running, and finish
states require matching request-bound observations. A status read never starts
or restarts work. Do not poll CI or GitHub.

## Evidence

A successful native work check is not final certification. The following remain
separate gates:

```text
prepared source
  -> native work pass
  -> final certification
  -> database admission
  -> authorized publication
```

Missing, stale, or mismatched observations are `UNKNOWN`, never a pass. No
provider pin, theorem status, project goal, or evidence classification changes
merely because this contract is read.

The expanded pre-reduction operational guide is preserved at
`ci/archive/CI_WORKFLOW_2026-12-04.md`.
