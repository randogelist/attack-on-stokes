# Erdős 687 square-sieve precompile harness

Purpose: compile the existing project-native module
`AttackOnCollatz.SieveCRT` and its transitive Lean imports on the
authorized native Leaner-01 worker, without importing the full AttackOnCollatz
package into the Erdős target.

This is a cache-producer workspace only. It does not change
`Erdos687Jacobs/lakefile.lean`, package imports, or the theorem target.

## Minimal source closure

`SieveCRT` imports `SieveEnergy`, which imports `FiniteSquareSieve`; that
imports `FiniteReindex`, then `Inputs`, then `Definitions`, then Mathlib.
Lake's explicit root selection builds this chain and its actual import
closure only.

## Dependency identity

This harness now uses the exact upstream Mathlib Git revision and transitive
manifest from Erdos687Jacobs: db584cd6d46c92f209a44c0f1c829460d327499d.
This deliberately aligns the precompile cache key with the target package.
The donor source was originally developed against NativeMathlib433, so this
build will also test whether its imports are source-compatible with the
upstream pinned Mathlib tree. A successful build is still required before
claiming reusable imports.

## Execution

No local Lean/Lake/kernel execution is permitted. The consumer's pinned
CI_WORKFLOW authorizes immutable five-field requests through the private
randogelist/test scheduler to the assigned native E worker. This is a
native work-check/precompile only, not the unimplemented production API,
final certification, or proof admission. The user has assigned Leaner-01.

Expected eventual build target: `+Erdos687SquareSieveCache:leanArts`.
