# Conditional work check — first native failure and source repair

Request: universal-prime-monster-conditional-b6ca0bb5-e01-r1
Source: b6ca0bb57673700a91ad31010bd0844becbf8f6d
Worker: leaner-e-01 (Leaner)
Package: Irrationality-operator
Target: +UNIVERSAL_PRIME_MONSTER_THEOREM.ConditionalWorkCheck:leanArts
Run: 48167656747; attempt 1
Native result from operator-supplied diagnostics: FINISHED, exit 1,
phase build, 2026-12-08T21:40:24.288301+00:00.

Cache probes returned exit 3 (rebuild needed). CORE.supplication_01.Field
then built successfully. CORE.supplication_02.Circuits failed at the
constructor StraightLine.Program.constant: the coefficient type K has a
generic universe, but Program returned fixed Type (universe 0). Subsequent
unknown-Program messages follow the failed declaration. The conditional
root was not reached, so there is no conditional formal closure.

Source repair: introduce universe u in namespace StraightLine and replace
`inductive Program (K : Type*) : ℕ → Type` by
`inductive Program (K : Type u) : ℕ → Type u`.
All constructors, degree proof bodies, mathematical interfaces, explicit
conditional hypotheses and work-check target are preserved. No cache,
toolchain, services, Lake registration or unrelated files changed.

Classification: SOURCE_REPAIRED_UNVERIFIED.
A new immutable request is required for the repaired source. Its result
must be independently observed; this repair does not prove a native pass.
