# Collatz density and the newer quantitative passes

> Historical checkpoint from December 2026. See the [frontier and current evidence](../README.md) for the later bounds.

**30 December 2026 · Source snapshot [3f92c05eb784](https://github.com/randogelist/attack-on-stokes/commit/3f92c05eb784eb6702cfd18950d3f15267720f42)**

The ordinary hit count satisfies **A(X) ∼ δX**, with 0 < δ ≤ 1. Here A(X) counts positive starts through X that eventually hit 1. The [earlier positive-density review](Positive-natural-density.md) gives the checked theorem and records a separate effective lower bound at `2c3f98d389c2`. None of the passes reviewed here fixes δ or proves a larger asymptotic lower bound.

## How far does the finite estimate reach?

FinitePrefix on Leaner 02 proves [finite_window_weight](https://github.com/randogelist/attack-on-stokes/blob/6cb5a00066f8ef380c55c9d7defbd656a07e8d25/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Unconditional/FinitePrefix.lean#L286-L293). Set Q = 2⁴⁰, L = 3^(2³⁴), D = 2QL, and w = (2L)^Q / 4^(QL). For every integer t from D through 17D/16 inclusive,

**W(t) ≥ 3^(2³⁴ + 25) · w.**

[W(t)](https://github.com/randogelist/attack-on-stokes/blob/6cb5a00066f8ef380c55c9d7defbd656a07e8d25/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Inverse.lean#L16-L28) sums 3^(number of odd departures)/2^t over starts that land at 4 after exactly t shortcut steps. The proof [constructs a witness](https://github.com/randogelist/attack-on-stokes/blob/6cb5a00066f8ef380c55c9d7defbd656a07e8d25/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Unconditional/FinitePrefix.lean#L230-L239) in every residue class modulo 3^(2³⁴ + 25) at each such depth.

The [CofinalWeight route](https://github.com/randogelist/attack-on-stokes/blob/6cb5a00066f8ef380c55c9d7defbd656a07e8d25/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Assemble.lean#L41-L48) would suffice for the prescribed [COLLATZ_EXPLICIT_NATURAL_DENSITY](https://github.com/randogelist/attack-on-stokes/blob/6cb5a00066f8ef380c55c9d7defbd656a07e8d25/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Statement.lean#L17-L38) bound δ ≥ (0.099 w)/(2 log(4/3)). It needs W(t) ≥ 0.099 w − ε at arbitrarily large t for every ε > 0. The finite estimate exceeds that threshold throughout its interval. The unresolved point is how far the estimate extends.

## Other quantitative results

- Uniform prefix bound. [uniform_count](https://github.com/randogelist/attack-on-stokes/blob/5145acb9214828bea4fa22f2f144bf5999a012ed/Local_bin/CollatzUniformPrefixBound/CollatzUniformPrefixBound/main.lean#L15-L35) gives a single constant C ≥ 0. For every X and integer Y ≥ 1, the number of starts 1 ≤ n ≤ X whose entire trajectory stays above Y is at most **C X Y^(−0.05001)**. The exponent is explicit. C is existential. At Y = 1 this becomes C X, which by itself gives no improved estimate on δ.
- ShortRank prefix. [Prefix.main](https://github.com/randogelist/attack-on-stokes/blob/bb475cd58080bba196a9654f86f4c34656d016b6/Local_bin/CollatzDeltaOne/CollatzDeltaOne/ShortRank/Prefix/main.lean#L13-L36) proves that the relative hit frequency among the first X members of 3j + 2, including the subsequence X = 2ⁿ, tends to the same δ. The named `explicit_iff_scaled` proves equivalence to a [test at arbitrarily large binary scales](https://github.com/randogelist/attack-on-stokes/blob/bb475cd58080bba196a9654f86f4c34656d016b6/Local_bin/CollatzDeltaOne/CollatzDeltaOne/ShortRank/Prefix/Spine/Scale.lean#L40-L42). A proof that the test holds would still be needed.
- Coarsen on Leaner 03. [stopped_lifts](https://github.com/randogelist/attack-on-stokes/blob/de8c17d5eb672ddbcc82814ac46679b656180930/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Single/Stopped/Transfer/Difference/Words/Cut/Spine/Coarsen.lean#L138-L161) proves that a stopped weight at rank r is exactly the average of its 3^d lifts at rank r + d. This identity concerns the auxiliary distribution.

## Verification

I matched the following private scheduler requests and GitHub job logs to local worker records. The public evidence extract omits scheduler metadata. The counts in the last column cover project-local Lean files reached through imports and compared to the source snapshot using GitHub object IDs. They exclude Lean and Mathlib.

| Source | Native target | Build exit | Axiom reports | Matching files |
|---|---|---:|---:|---:|
| `5145acb92148` | CollatzUniformPrefixBound.main | 0 | 5 | 59/59 |
| `bb475cd58080` | ShortRank.Prefix.main | 0 | 9 | 69/69 |
| `de8c17d5eb67` | Coarsen | 0 | 4 | 75/75 |
| `6cb5a00066f8` | Unconditional.FinitePrefix | 0 | 0 | 8/8 |

All 18 printed lists contain only `propext`, `Classical.choice`, and `Quot.sound`. The finite-window build did not print a dedicated axiom list. A static scan of its eight local source files found no use of `sorry`, `admit`, or a new axiom declaration.

These are native work-check results. I used existing logs and source, without a new build or independent kernel audit. The 85 local files from the earlier qualitative density checks still matched this snapshot. Five imports of the older effective-bound check differed, so the effective bound stays tied to its tested revision. I excluded cache refresh workflows and counted no pending work as a pass.

[Evidence extract](Quantitative-density-evidence.json) · [Earlier review](Positive-natural-density.md)
