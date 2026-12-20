# Reducing the ordinary RH proof

The comparison target is Mathlib's `_root_.RiemannHypothesis`. The package
compares the dependencies of alternative mathematical arguments. The
separate batched experiment compares two closed theorem statements.

## Closed square estimate

The [native work pass](https://github.com/randogelist/test/actions/runs/50567720109)
for [9e9551f322](https://github.com/randogelist/attack-on-stokes/tree/9e9551f322ffc24138d3d458af57753178f76e63/rh-red)
checks these declarations in [Provider.lean](RHRed/Provider.lean).

    theorem RHRed.primeSquareLower : RHRed.PrimeSquareLower
    theorem RHRed.viaPrimeSquares : RiemannHypothesis

[LocalCap.lean](RHRed/LocalCap.lean) specializes the compact estimate
at tolerance 1/(128(1 + log X)). At the height used in the explicit
formula we only need X^Re(ρ) ≤ 2√X. [Explicit.lean](RHRed/Explicit.lean)
uses one height T = X^(3/4) over the entire interval [T,X].
[Wave.lean](RHRed/Wave.lean) integrates each zero term, giving the
additional denominator ρ+1. [Mass.lean](RHRed/Mass.lean) sums the
resulting weights uniformly in T. [Error.lean](RHRed/Error.lean)
bounds the truncation error and the loss below T.

| Complete endpoint | Estimated ERC |
|---|---:|
| RHInterchange.directRH | 89,381,118 |
| RHRed.primeSquareLower | 89,875,377 |
| RHRed.viaPrimeSquares | 89,912,385 |

The comparison checks the axiom lists and tracks dependencies through
types and proofs. It requires the compact arithmetic theorem in both
new closed endpoints and rejects the named preexisting RH and GRH
providers. The new proof adds 856,882 compound nodes to the direct
baseline, or about 531,267 estimated ERC. Keep the direct route for size.
The implication counts below exclude the cost of the square estimate.

[B-Tier.txt](B-Tier.txt) derives the signed Möbius estimate from
the closed square bound on paper. It also describes how an external
tensor comparison could supply the finite zero bound in a different
proof. Only the compact route is implemented here.

## Ordinary prime powers at squares

[PrimeBase.lean](RHRed/PrimeBase.lean) works at modulus one. Its
arithmetic input is one constant K ≥ 0 such that, for every integer n ≥ 1,

    n⁴/2 − K n³ ≤ ∑_{0 ≤ j ≤ n²} (n² − j) Λ(j).

Here Λ is the von Mangoldt function. The following two theorems have
the identical statement `PrimeSquareLower → RiemannHypothesis`.

* [`fromPrimeSquares`](RHRed/PrimeShortcut.lean) uses monotonicity to
  extend the bound to all integers N with error at most (K + 2) N √N.
  The project identity `log_product_eq_sum` converts the sum to a finite
  product. The integrated deficit then gives a normalized rate for primes
  which is converted back to a bound on the signed primitive.
* [`fromPrimeSquaresDirect`](RHRed/DirectSum.lean) uses Abel summation
  directly on Λ. For any x ≥ 1 it takes n = ⌊√x⌋. The integral of the
  Chebyshev function can only increase from n² to x, and the main term
  increases by at most 2 x √x. Integration by parts gives the signed
  primitive bound directly, keeping all prime powers throughout.

Both use an exponent between 1/2 and the real part of a putative zero.
`PNTPolar.polarIdentity` and `SignedLandau.right_nonvanishing` exclude that
zero, and `RHNative.riemannHypothesis_of_zeroFreeRightStrip` gives RH.

`RHRed.fromHalfPrimitive` is a separate sufficient condition using the
signed primitive at exactly 1/2. This separate condition remains a
hypothesis.
`RHRed.compareRoutes` checks the axiom lists and rejects a conditional route that
reaches the old compact estimate, the baseline, or the named RH/GRH
providers. It reports shared and exclusive compound nodes for each route.
It also checks the two theorem types for equality and rejects dependencies
on the cyclotomic product or the two normalization lemmas in the direct
proof. The difference between these two implication counts measures the
cost of the interchange before adding a proof of the common hypothesis.

## Closed reference measurement

The [single-step build](https://github.com/randogelist/test/actions/runs/50558404915)
at [c8d1f915db](https://github.com/randogelist/attack-on-stokes/tree/c8d1f915dbb120066de971f26e9f7f6bc9bf4f31/rh-red)
passed on Leaner-02. Its baseline had 144,163,093 compound nodes and its
candidate had 143,041,786. Both reported the same three standard axioms.
The estimated saving was 695,210 ERC. The final module took 962 seconds.
The [batched build](https://github.com/randogelist/test/actions/runs/50560429072)
at [7a2737a90a](https://github.com/randogelist/attack-on-stokes/tree/7a2737a90af8bd7f2b5e93fc5210c0a6b5876dd7/rh-red)
reproduced both counts. Its four parallel scans each took 78 seconds.
The eight rewrite modules took 31 to 85 seconds each and the final
comparison took 12 seconds.

## Checkpoints

The entry target `+RHRed:leanArts` reuses discovery and the four scans to
measure mathematical alternatives without replaying the old rewrites.
The separate `+RHRed.Batched:leanArts`
target retains the following checkpoints.

| Module | Work |
|---|---|
| `RHRed.Discover` | Index declarations reachable from the baseline |
| `RHRed.Scan01` through `Scan04` | Count four disjoint parts in parallel when resources allow |
| `RHRed.Plan` | Merge the counts and group eligible theorems by total expression size |
| `RHRed.Batch01` through `Batch08` | Rewrite and check proofs in dependency order |
| `RHRed.Batched` | Check the closed target and compare the two complete graphs |

Lean stores the index, scan results, plan and name mappings in the module
outputs. Each rewrite batch imports its predecessor's checked theorems.
An interrupted build can reuse completed modules when their artifacts are
available and their inputs still match. Only the reduction tools use native
precompilation. The worker assignment stays unchanged.

## Comparing complete proofs

[RHInterchange.lean](RHInterchange.lean) supplies the baseline
`RHInterchange.directRH`. It applies the [analytic criterion](RHCriterion.lean)
to the [compact arithmetic estimate](../LeanCutout/CompilePackets/RemoteAHVR/upstream/RHNative/CompactPrimeError.lean).

[Batched.lean](RHRed/Batched.lean) asks the [reducer](RHRed/Reduce.lean) to construct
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

The earlier archive scan of `directRH` counted 144,635,790 compound nodes
by object identity, giving 89,674,190 estimated ERC at the same conversion
rate. The structural scan merges equal expressions within each declaration.
Both baselines reached 206,757 declarations. Compare both proofs within one
run and round the difference once.

## An arithmetic alternative at squares

[Finite.lean](RHRed/Finite.lean) imports the analytic criterion without
`RHNative.CompactPrimeError`. Its target is
`RHRed.fromSquareBound : RHRed.SquareBound → RiemannHypothesis`.

For each auxiliary prime in the class 9239 modulo 18480 and each natural
number k, the proposed bound allows a constant depending on the prime and k.
It concerns the weighted prime error only at sufficiently large integer
squares, with exponent 1/(k + 1) − 1/2. Rounding √x up to the next integer
increases the finite sum and costs at most 2/√x in the logarithmic term.
Choosing k large absorbs this loss and the constant.

An independent proof of `SquareBound` is still missing. The count for this
implication excludes the cost of that proof. It must stay separate from the
comparison of the two closed endpoints.

## Native target

The assigned Leaner worker builds `+RHRed:leanArts` from `rh-red` with Lean
4.33.0. The log reports the baseline, the conditional and complete
counts and the axiom checks. All package dependencies use local paths. See the compact project's [notice](../LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/NOTICE)
and [license](../LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/LICENSE).
