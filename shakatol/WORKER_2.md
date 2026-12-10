# SHAKATOL on native worker 2

The package is `shakatol`, the target is `+Shakatol:leanArts`, and the assigned native runner is `Leaner-02` (slot `02`). The private scheduler is `randogelist/test`.

## Recorded work check

| Field | Verified value |
| --- | --- |
| Source commit | `e3c733dd34e380585c8008f0cef9b96dbc36b152` |
| Immutable request | `shakatol-e3c733dd-e02-r1` |
| Native job | [Run 48511235313, attempt 1, job 149029851216](https://github.com/randogelist/test/actions/runs/48511235313/job/149029851216) |
| Terminal event | `finished`, phase `build`, exit `0` |
| Native finish (UTC) | `2026-12-10T09:10:25.848577+00:00` |
| Evidence level | Native worker work pass for this source and target |

## Reading a later request

Recover the source revision, package, target and slot from its immutable scheduler request. Use the job bound to that request. When its completed log is available, a single authenticated read of that job's log exposes the runner's `LEANER_TEST` events. Match the request, source repository and full commit, package, target, slot, runner, run and attempt. The `finished` event carries the terminal phase and exit code. This route can supply the result directly to a connected assistant.

A nonzero `lake-exit` in phase `cache-probe` describes a cache lookup. In the recorded run, those events preceded the successful `build`. A build failure calls for the matching compiler diagnostics. When the job log lacks the terminal event, use the installed request-bound native diagnostics reader on worker 2. A missing terminal record leaves the result unknown. Each new source revision needs its own matching record.
