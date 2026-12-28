# Langlands comparison · 28 December 2026

**Follow-up** — [Sharp block widths and the project WA03a proof](Results.md) · [Proof size comparison](Metrics.md)

**The closest match is the local Satake criterion.** The two formulations agree for finite tuples of positive rank with product of absolute values one. The global and local Langlands counterexamples concern the freedom allowed by the benchmark definitions.

## What was submitted

| Target | Submission | Conclusion |
|---|---|---|
| [Global functoriality](https://github.com/lefttosolve2/open-math-agents/blob/ef6d8029acdce3fa34a364f9a40982e6d941cd5c/proofs/wpc-langlands-functoriality.lean) | [#324051](https://github.com/lefttosolve2/open-math-agents/pull/324051) and [#324048](https://github.com/lefttosolve2/open-math-agents/pull/324048) merged. [#324050](https://github.com/lefttosolve2/open-math-agents/pull/324050), [#324055](https://github.com/lefttosolve2/open-math-agents/pull/324055) and [#324061](https://github.com/lefttosolve2/open-math-agents/pull/324061) closed without merging. | All five patches choose a singleton source and empty target. No target representation can be returned. |
| [Local Langlands](https://github.com/lefttosolve2/open-math-agents/blob/ef6d8029acdce3fa34a364f9a40982e6d941cd5c/proofs/wpc-local-langlands.lean) | [#225086](https://github.com/lefttosolve2/open-math-agents/pull/225086) merged. [#225078](https://github.com/lefttosolve2/open-math-agents/pull/225078) closed without merging. | The merged disproof assigns a representation an invalid parameter. The alternate patch gives a single parameter an infinite fibre. |
| [Satake power sums](https://github.com/lefttosolve2/open-math-agents/blob/ef6d8029acdce3fa34a364f9a40982e6d941cd5c/proofs/arxiv-1812.05203.lean) | [#362979](https://github.com/lefttosolve2/open-math-agents/pull/362979) and [#362987](https://github.com/lefttosolve2/open-math-agents/pull/362987) merged. The checked proof here uses the version on main. | Under the unit-product condition, temperedness is equivalent to subexponential growth of complex power sums and to every radius being at most one. |
| [Categorical local Langlands](https://github.com/lefttosolve2/open-math-agents/blob/ef6d8029acdce3fa34a364f9a40982e6d941cd5c/proofs/the-categorical-local-langlands-conjecture-of-fargues-and-sc-p-0065.lean) | [#388840](https://github.com/lefttosolve2/open-math-agents/pull/388840) merged. Source reviewed only. | Gives a generator criterion for a triangulated adjunction. The geometry needed to identify the relevant subcategory remains separate. |

## Direct comparison

For rank n > 0, write P(k) = Σ αᵢᵏ and M(k) = (Σ |αᵢ|^(2k)) / n.

* `Comparison.radial_iff_powerSums` proves that M is bounded along an unbounded sequence of natural numbers if and only if for every R > 1 there is a C with |P(k)| ≤ C Rᵏ for every k ≥ 0. It uses the [project's local definitions and unit-product lemma](https://github.com/randogelist/attack-on-stokes/blob/04e1c12fb487a74702da34c9b40a2cc33bc39020/langlands-assembly/LanglandsAssembly/PLSIHVRSatakeTransport.lean#L47-L60) and the [submitted proof](https://github.com/lefttosolve2/open-math-agents/blob/ef6d8029acdce3fa34a364f9a40982e6d941cd5c/proofs/arxiv-1812.05203.lean).
* `Comparison.sharpPrefactor` gives the least C as n for tempered parameters. The lower bound follows at k = 0. The normalized radial mean is exactly 1 at every order by `Comparison.radial_eq_one`.
* `Comparison.oddCancellation` shows why sampling matters. For (2, −2, 1/2, −1/2), the product of the radii is one and P vanishes at every odd order, yet P fails the full growth condition.
* `Comparison.inhabitedFailure` takes infinitely many places, two singleton representation types, two Boolean parameter types, an identity map and no ramification. The parameters disagree at every place. Inhabited types alone cannot repair the benchmark statement.

The [project transfer specification](https://github.com/randogelist/attack-on-stokes/blob/04e1c12fb487a74702da34c9b40a2cc33bc39020/PriorityBase/CanonicalURH/CanonicalURH/Spine/Langlands.lean#L26-L53) compares every place for each supplied request. Its `to_urh` proof uses arithmetic and realization. [REALIZED_URH](https://github.com/randogelist/attack-on-stokes/blob/04e1c12fb487a74702da34c9b40a2cc33bc39020/PriorityBase/CanonicalURH/CanonicalURH/main.lean#L134-L144) uses realization alone to derive an equivalence with zero cuspidal energy. For a strict bound below one at a single time, it also takes the cusp laws. The submissions above supply neither realization nor the energy estimate. The separate [project moment transport](https://github.com/randogelist/attack-on-stokes/blob/04e1c12fb487a74702da34c9b40a2cc33bc39020/langlands-assembly/LanglandsAssembly/PLSIHVRSatakeTransport.lean#L146-L161) is still an input in the global implication.

## Checks

[Canonical URH r1](https://github.com/randogelist/test/actions/runs/52046614511/job/160927699883) failed on an unresolved `singletonBit` in Gap.lean. [r2](https://github.com/randogelist/test/actions/runs/52047031847/job/160929057106) succeeded and printed only standard axioms for REALIZED_URH. The separate [Laguerre v7 build](https://github.com/randogelist/test/actions/runs/47537357113/job/145727704342) checked the 5/4 polynomial estimate and 677/1000 decay factor. They bound different quantities.

[Compare.lean](Compare.lean) is a standalone check with the three benchmark proof bodies under distinct names and the necessary project declarations copied into one file. It inlines the theorem types in place of the benchmark wrappers. The source header records both snapshots and a Mathlib spelling update. The six benchmark source files were identical at the later commit `cac04346d9c6a67a6813202fcfad109470a3fe55`. The [log](check.log) covers ten declarations on Lean 4.33.1 with cached Mathlib. All reported only propext, Classical.choice and Quot.sound. This check does not rebuild the full projects.

To repeat in a Lean 4.33.1 environment with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, run `lake env lean Compare.lean`.
