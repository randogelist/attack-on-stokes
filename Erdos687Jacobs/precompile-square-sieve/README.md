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

This harness uses the same repository-local `NativeMathlib433` path package
as the donor source and pins Lean 4.33.0. It is not yet certified compatible
with the Erdős package's upstream Mathlib git dependency. Do not attach the
resulting Mathlib imports to Erdos687Jacobs until full dependency/cache
identity has been reconciled.

## Execution

No local Lean/Lake/kernel execution is permitted. The consumer's pinned
CI_WORKFLOW authorizes immutable five-field requests through the private
randogelist/test scheduler to the assigned native E worker. This is a
native work-check/precompile only, not the unimplemented production API,
final certification, or proof admission. The user has assigned Leaner-01.

Expected eventual build target: `+Erdos687SquareSieveCache:leanArts`.
