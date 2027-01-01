# FrozenReduction r1

The requested target is `+CollatzDeltaOne.FrozenReduction.main:leanArts`.
The seven project modules and the 91 modules under `vendor/FrozenDescent`
are unchanged from the primary PreLean r1 source. The separate Lean 4.33
conditional project is outside this package.

The proof imports `IntervalSolution` and uses `CollatzInterval.fast_count`.
The common progression density uses the stable-set argument in
`FrozenDescent.Density.Main`. The latter source subset comes from
[Banthia's density revision](https://github.com/anotb/collatz-density-local/tree/13d5a77337e26bec24e11c0b70c441deddf3a15c)
with the import prefix changed from `Level.Descent` to `FrozenDescent`.
See [the license](vendor/LICENSE) and [the original notice](vendor/NOTICE).

## Native dependencies

The private E controller checks the Lean 4.35.0-rc2 installation, stages
the manifest's pinned Git checkouts from the compatible native cache and
checks the revisions. The five Collatz Git entries are import-only locks
for that controller. Lake loads Mathlib and the local `FrozenImports`
package directly. Regenerating the lock with an ordinary Lake update
would discard the import-only entries.

The package expects the compiled imports for the exact
[interval proof](https://github.com/anotb/collatz-density-local/tree/4054f88bfe7775b873b2da95805eb8a397bfb1f9)
and its four Collatz dependencies in the native checkouts. It stops if the
trees or `IntervalSolution.olean` are absent. The native configuration
links their Lean artifacts into a private import directory because
`Level.Five` spans two packages. It rejects conflicting links. It never
builds the upstream generator targets or changes their checkouts.
Both local libraries depend on the manifest as a build input.

This package is for a native work check. Availability and compatibility
of the compiled dependencies require evidence from the assigned worker.
