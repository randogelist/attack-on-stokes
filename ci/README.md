# Continuous integration on WSL-Leaner

The shared [CI workflow specification](../CI_WORKFLOW.md) and
[machine-readable contract](workflow.json) define the operational build route.
The private [randogelist/test main](https://github.com/randogelist/test/tree/main)
is the only scheduler-facing repository for the native E: worker pool.
Publish immutable research sources and submit explicitly assigned requests
there. There is no automatic project-push compilation or fallback.

## Active route

1. Publish a source commit; select the exact package, Lake target and assigned worker.
2. Add the immutable five-field request to Test main as specified in the contract.
3. The [Test workflow](https://github.com/randogelist/test/blob/main/.github/workflows/unified-leaner.yml)
   validates requests and routes them to the designated native slot.
4. Read the matching native diagnostic state and output using the commands in
   [the shared specification](../CI_WORKFLOW.md). No CI/GitHub polling.
5. Preserve results and make separately authorized corrections or retries.
   Keep the binary/cache on E:. A work pass is not final certification.

The twelve workers use native Debian WSL2, pinned toolchains and compatible
dependencies on E:, 16 configured Lean threads per job, private writable
outputs, and shared compatible cache reuse. No new RAM concurrency cap.
The 24-job regression and native diagnostic fixture tests are documented
in the shared contract. They do not prove any research theorem.

## Historical and auxiliary procedures

The previous [CI guide](archive/README-before-unified-leaner.md) and
[PriorityBase certification workflow](archive/priority-base-certification.yml)
are retained for historical interpretation. The former direct leaner-stokes
listener workflow is no longer active on this main branch; its prior receipts
remain valid within their own evidence scope. A replacement final-certification
route through Test needs separate authorization and implementation, including
any explicit digest operations. The old certificate script is preserved, not
invoked by the new work-check workflow.

Existing source inspection, import records, native-only checks and cache
scripts remain available. Historical commands that execute Lean/Lake or
hash artifacts are not blanket authorization for new execution. Only assigned
native E work may compile. See [native import register](../endpoints/native-imports/README.md),
[parallel bridge retirement register](../endpoints/PARALLEL_BRIDGE_WORKFLOW_RETIREMENT.md),
[formalization evidence](../docs/FORMALIZATION.md) and
[retired Netcup configuration](archive/netcup/README.md).

[Environment configuration](environment.json). No new provider pin adopted.
No connected direct assistant endpoint or production certificate service is
claimed.
