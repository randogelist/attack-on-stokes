# Native compile-once handoff (prepared, not executed)

Use the exact published source revision containing this file, package `LeanCutout/NativeMathlib/MMSMFoundation`, Lean 4.33.0, and the unchanged eight-package lock. Assign one native E: WSL-Leaner worker explicitly. All binaries and logs stay on E:. No assistant-local execution or GitHub-hosted Lean execution.

1. Submit an immutable ordinary Test/main request for `+MMSMFoundationImports:leanArts` on that worker. Require matching native terminal evidence. A cache-hit work pass alone does not establish a fresh producer build.
2. Only after matching producer success, request `+MMSMFoundation:leanArts` at the same exact source revision and same worker. The receiver imports the producer and the 13 copied project modules in one Lake graph. Record whether the compiler rebuilt any Mathlib modules; do not assume reuse from exit zero.
3. For a reuse claim, establish a compatible no-build replay/readback using the existing native cache contract and exact request binding. If a necessary artifact is missing or incompatible, record the obstruction; do not silently substitute an external Mathlib provider or another worker.

The ordinary scheduler currently classifies packages with no external Mathlib manifest entry under the `lean-only` cache basis. That broad basis alone is not a compatibility guarantee. Exact toolchain, dependency lock, local Mathlib sources, library configuration, artifact compatibility and native evidence must agree. No cache-controller change, remote cache upload, provider-pin adoption, or theorem certification is proposed. Production caller migration remains a separate source change after native evidence; this is only an isolated receiver.
