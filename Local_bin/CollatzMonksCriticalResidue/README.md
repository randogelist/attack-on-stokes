# CollatzMonks.CriticalResidue.main r13

The named native work check is `+CollatzMonks.CriticalResidue.main:leanArts`.
The ten files under `CollatzMonks/CriticalResidue` are the primary r13
source closure. No alternative entry point is used. The theorem includes
the ordinary progression limits and the floor 3 / 2^38053. Its centered
deadline implication keeps its premise.

## Dependencies

* Lean 4.35.0-rc2 and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`.
* The one-line public import in `Level/Descent/Density/Main.lean` exposes
  [R7Descent.Density.Main](../CollatzDeltaOneBitwiseVisits/R7Descent/Density/Main.lean).
  Its 91-module closure comes from [Rahil Banthia's progression revision](https://github.com/anotb/collatz-density-local/tree/13d5a77337e26bec24e11c0b70c441deddf3a15c/Level/Descent).
  The [existing port and notices](../CollatzDeltaOneBitwiseVisits/THIRD_PARTY)
  preserve the original declaration namespaces. The build uses a single
  copy of the shared foundation from the interval revision.
* [IntervalSolution](https://github.com/anotb/collatz-density-local/blob/4054f88bfe7775b873b2da95805eb8a397bfb1f9/IntervalSolution.lean)
  supplies `CollatzInterval.fast_count`. This check requires existing
  compatible native imports for CollatzInterval, CollatzFoundation,
  CollatzPairs, CollatzSources and CollatzVisits. The native controller
  stages pinned Git entries from the lock under `.lake/packages` and
  checks their revisions. The local packages in `Imports` supply only
  those import paths. No interval package build scripts, challenge
  templates or table generation targets are registered. Missing imports
  must fail the check. Preserve these controller entries in the lock.

This package is isolated from the Lean 4.33.0 project. Native availability,
elaboration and certification require separate evidence.
