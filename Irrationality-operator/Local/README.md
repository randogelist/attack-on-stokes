# FRONTDOOR from repository sources

The `FrontdoorLocal` package builds the existing `Frontdoor.WorkCheck` and
`NativeImports.WorkCheck` from their original sources. The public theorem
remains `NumberTheory.Frontdoor.frontdoor_native (b : Nat) (hb : 2 ≤ b)` with
result `NumberTheory.Frontdoor.Statement b`.

The package uses the shared Lean foundation in
[LeanCutout](../../LeanCutout/NativeMathlib/MMSMFoundation/README.md).
The [source inventory](LOCAL_IMPORT_CLOSURE.json) lists the reachable project
modules, the 362 additions from the pinned Mathlib revision and the five
ProofWidgets inputs. The Lake manifest has zero external dependencies.

The native worker target `+FrontdoorLocalCheck:leanArts` checks where each
imported module resolves and rejects proof axioms outside `propext`,
`Classical.choice` and `Quot.sound` for the theorem, its compatibility alias,
and its public measure and facade endpoints.

The source inventory is complete by static inspection. This package awaits
its assigned native E worker build. The [existing A-Tier receipt](../FRONTDOOR_ATIER.md)
covers the frozen original package and theorem.
