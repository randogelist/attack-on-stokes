# Positive natural density for the Collatz basin of 1

> Historical checkpoint from December 2026. See the [frontier and current evidence](../README.md) for the later bounds.

**30 December 2026 · 20:56 CET snapshot**  
This addendum updates the [17:28 review](Collatz-endpoints.md). Later Leaner 02 builds establish a strictly positive ordinary natural density in the formalization. Both the limit and strict positivity are conclusions. The result leaves the value of the density and universal convergence open.

## What was counted

Let C(n) equal n/2 for even n and 3n + 1 for odd n. Write H(X) for the number of positive integers n ≤ X for which some iterate of C reaches 1. The checked result is

**H(X)/X → δ for a unique δ with 0 < δ ≤ 1.**

The [iteration](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDensity.lean#L141-L146) and [predecessor predicate](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDensity.lean#L228-L233) use the ordinary map, allow zero steps for n = 1, and exclude n = 0. [DensityCounts.count](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/DensityCounts.lean#L8-L20) filters distinct numbers below its cutoff. Thus [the statement](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Statement.lean#L29-L33) uses X + 1 in the count and X in the denominator. This is a limit over all positive integer cutoffs.

## Where strict positivity enters

[CollatzDeltaOne.Positive.Trimmed.main](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Trimmed/main.lean#L13-L18) has no hypothesis. Its proof is `close rate`. The [rate theorem](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Rate.lean#L192-L197) supplies a uniform bound K/(t + 1)² for the one-step loss, from t = 50,000 onward. The [closing argument](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Close.lean#L67-L124) chooses a fixed depth T large enough that K/T ≤ 1/4. It keeps a positive contribution from one residue as depth grows, then uses the density limit to prove δ > 0.

The [certificate](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Trimmed/Prefix/Certificate.lean#L14-L53) also gives an integer c > 0 such that Y < c H(Y) for **every** positive Y. The [schedule theorem](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Trimmed/Prefix/main.lean#L12-L26) gives 1/c ≤ δ and a unique limit. The time allowed to witness hits can grow with the cutoff.

## Successful build evidence

| Tested source | Native target | Finished in Berlin | GitHub job |
|---|---|---|---|
| `d83693274cca` | Positive.Trimmed.Prefix.Certificate | 20:44:11 | 163513113191 |
| `d83693274cca` | Positive.Trimmed.Prefix.main | 20:46:33 | 163513113212 |
| `2c3f98d389c2` | Positive.Trimmed.Check | 19:55:03 | 163474830340 |

All three were build-phase passes on attempt 1 with exit code 0. The private scheduler requests, GitHub job logs and local native receipts agree. The two later builds both printed the axiom dependencies of `CollatzDeltaOne.Positive.Trimmed.main` as `propext`, `Classical.choice`, and `Quot.sound`. All 43 axiom reports across these jobs showed this same list. No `sorryAx` or custom axiom appeared. The [evidence extract](Positive-density-evidence.json) records the source commits, target names, printed dependencies and source comparisons.

## Earlier effective bound

At `2c3f98d389c2`, [positive_prefix_limit](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Trimmed/Prefix.lean#L13-L25) gives the strict inequality

**δ > 1 / (3 · 2^(2 · 3^(T−1)))**, where T = 50,000 + ⌈4K⌉.

The [bound module](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Trimmed/Bound.lean#L17-L49) fixes K as `Effective.lossConstant` using elementary constants and finite operations. [Trimmed.Check](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Trimmed/Check.lean#L11-L26) checks this route together with positivity. The lower bound is extremely small. It is separate from the prescribed [COLLATZ_EXPLICIT_NATURAL_DENSITY](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Statement.lean#L35-L38) target.

## Evidence scope

I followed local Lean source imports from the two later targets and compared GitHub file object IDs with [main at de8c17d5eb67](https://github.com/randogelist/attack-on-stokes/commit/de8c17d5eb672ddbcc82814ac46679b656180930). All 85 local files matched. For the earlier effective-bound check, 83 of 88 files matched. The five changed imports are listed in the evidence extract. External Lean and Mathlib imports were outside this comparison.

These are existing native work checks, which may reuse compiled dependencies. This review used static source and receipts. It did not rerun Lean, rebuild from a clean cache, or perform independent kernel certification. Nothing here proves δ = 1, and even density one would leave the possibility of a zero-density exceptional set.
