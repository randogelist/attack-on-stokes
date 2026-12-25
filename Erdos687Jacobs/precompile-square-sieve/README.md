# Erdős 687 square-sieve precompile harness

Purpose: compile the existing project-native module
`AttackOnCollatz.FiniteSquareSieve` and its transitive Lean imports on the
authorized native Leaner-01 worker, without importing the full AttackOnCollatz
package into the Erdős target.

This is a cache-producer workspace only. It does not change
`Erdos687Jacobs/lakefile.lean`, package imports, or the theorem target.

## Minimal source closure

`FiniteSquareSieve` imports `FiniteReindex`, which imports `Inputs`, which
imports `Definitions`, which imports Mathlib. Lake's root selection should
build this root and its actual import closure only.

## Dependency identity

This harness uses the same repository-local `NativeMathlib433` path package
as the donor source and pins Lean 4.33.0. It is not yet certified compatible
with the Erdős package's upstream Mathlib git dependency. Do not attach the
resulting Mathlib imports to Erdos687Jacobs until full dependency/cache
identity has been reconciled.

## Execution

No local Lean/Lake/kernel execution is permitted. No CI request is submitted
until an authorized, independently verified native E worker route exists.
The current workflows-paradise v3.0.0 provider describes the runtime as
unimplemented/unverified and requires separate Lean execution authorization.

Expected eventual build target: `+Erdos687SquareSieveCache:leanArts`.
