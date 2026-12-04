# Nativizer 04 — pinned set compatibility

This additive candidate compares the existing Init-only Nativizer05 predicate core with the exact Mathlib set definitions at db584cd6d46c92f209a44c0f1c829460d327499d. It contains five definitional equalities and two membership bridges. The live caller is not changed. The separately isolated Nativizer04Compatibility target contains the same candidate and both live finite-window proof bodies, with the complete 144-module Mathlib source cutout. No compiler result, verified import replacement, or evidence promotion is claimed. See MANIFEST.json.

## N04.3 — measurable window continuity

`WindowContinuity.lean` specializes the pinned Mathlib continuity-from-below and continuity-from-above proofs to the exact MMSM window setting (Nat-indexed measurable sets and a probability law). It uses the project-owned Nativizer02 first-occurrence decomposition and measure-additivity interfaces. The six local declarations and residual dependency edges are recorded in `WINDOW_CONTINUITY.json`; upstream theorem excerpts are retained in `UPSTREAM_WINDOW_CONTINUITY.txt`. A concurrent caller edit prevented safe rewiring; the local candidate is retained separately. This is declaration-level extraction/adaptation, not a second complete Mathlib module cutout. The shared Mathlib structures remain. Uncompiled; no verified replacement marker.

The alternate receiving module `WindowContinuityReceiver.lean` exports
`BTierLeanTreeMirror.MMSM.window_mass_native04` with the exact live
`window_mass` signature (only its declaration name differs). Native
work-check target: `+BTierLeanTreeMirror.NativeImports.Nativizer04.WindowContinuityReceiver:leanArts`
in package `B-Tier-Lean-Tree-Mirror`. This preserves the concurrently installed
Nativizer05 caller while making N04.3 independently addressable. No compile
request has been submitted.

## N04.4 — complete-lattice source closure

The separate `LeanCutout/MathlibNative/Nativizer04Order` package contains 208 pinned Mathlib modules (64 additional to the 144-module set cutout) and a local indexed-bound/congruence core. The identical project-side core is `CompleteLatticeCore.lean`; 10 order-lemma references in the N04.3 alternative proof now call it. Original theorem statements and live MMSM caller are unchanged. Static source preparation only; no native compiler receipt.

## N04.5 — ENNReal arithmetic source closure

The separate `LeanCutout/MathlibNative/Nativizer04ENNReal` package contains 657 pinned upstream Mathlib modules, reusing Nativizer01's 504-module real foundation and adding 153 modules. `ENNRealCore.lean` supplies nine local arithmetic declarations. The bounded complement theorem in our alternate continuity chain now calls that core. All live MMSM caller statements remain unchanged; shared arithmetic/measure foundations and native compiler verification remain open.

## N04.6 — measurable-space subroot extraction

`MeasurableSetCore.lean` supplies nine local sigma-algebra closure declarations, adapted from the pinned Mathlib `MeasurableSpace.Defs` source. The direct Nat union law uses the canonical class field; countable union, complement, intersection and set difference use that local chain. Six references in our alternate continuity proof/receiver now call these local declarations. The larger measure-space cutout contains 1,003 source-identity-matched upstream modules; the six measurable-space subroots are statically closed, while 76 discovered imports remain pending for the full roots. All live MMSM caller declarations remain unchanged. Prepared source only.
