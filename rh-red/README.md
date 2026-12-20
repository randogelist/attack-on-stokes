# Reducing the ordinary RH proof

The comparison target is Mathlib's `_root_.RiemannHypothesis`. The package
contains two experiments. Only the first compares closed theorem statements.
The sources need a native build before any savings can be claimed.

## Comparing complete proofs

[RHInterchange.lean](RHInterchange.lean) supplies the baseline
`RHInterchange.directRH`. It applies the [analytic criterion](RHCriterion.lean)
to the [compact arithmetic estimate](../LeanCutout/CompilePackets/RemoteAHVR/upstream/RHNative/CompactPrimeError.lean).

[RHRed.lean](RHRed.lean) asks the [reducer](RHRed/Reduce.lean) to construct
`RHRed.reducedRH` with that exact type. It keeps existing definitions and
statements, including every proof they require. It then visits the remaining
project theorems in dependency order. The [rewrites](RHRed/Rewrite.lean)
remove redundant equality steps and combine repeated congruence and
transitivity steps. Each changed proof is submitted as a fresh theorem to
Lean's kernel. The build compares the axiom lists and rejects any axiom
outside `propext`, `Classical.choice` and `Quot.sound`.

The comparison walks each root separately, following both types and values.
It counts each reachable declaration once, including new helper theorems.
Within each declaration it counts structurally distinct applications,
binders, lets and projections. A change of 100 compound nodes corresponds to
about 62 records in the earlier scan model. Exact ERC requires an uncompressed
LeanExport count. Keep the baseline if the candidate is larger.

## An arithmetic alternative at squares

[Finite.lean](RHRed/Finite.lean) imports the analytic criterion without
`RHNative.CompactPrimeError`. Its target is
`RHRed.fromSquareBound : RHRed.SquareBound ? RiemannHypothesis`.

For each auxiliary prime in the class 9239 modulo 18480 and each natural
number k, the proposed bound allows a constant depending on the prime and k.
It concerns the weighted prime error only at sufficiently large integer
squares, with exponent 1/(k + 1) ? 1/2. Rounding ?x up to the next integer
increases the finite sum and costs at most 2/?x in the logarithmic term.
Choosing k large absorbs this loss and the constant.

An independent proof of `SquareBound` is still missing. The count for this
implication excludes the cost of that proof. It must stay separate from the
comparison of the two closed endpoints.

## Native target

The assigned Leaner worker builds `+RHRed:leanArts` from `rh-red` with Lean
4.33.0. The log reports both complete counts, the conditional count and the
axiom checks. All package dependencies use local paths. See the compact project's [notice](../LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/NOTICE)
and [license](../LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/LICENSE).
