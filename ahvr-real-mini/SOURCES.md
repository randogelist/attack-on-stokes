# AHVRRealMini

This Lean 4.33.0 candidate extracts the forward implication from [AHVRRealCompleteness r2](https://github.com/randogelist/attack-on-stokes/blob/ca1efc6e32c7429c647fbf59e701861cbc5ac5cc/ahvr-real-completeness/AHVRRealCompleteness/main.lean). The reduced package has had static review only. The [Leaner 02 result](https://github.com/randogelist/test/actions/runs/52055067968/job/160954929782) covers the original revision. No new worker result or axiom audit is claimed.

## Endpoint

```lean
theorem AHVRRealMini.main (h : AHVRRealMini.CX_COMPLETENESS_R) : RiemannHypothesis
```

The definition of sequential completeness is identical to r2 in the new namespace. The endpoint is Mathlib's RiemannHypothesis. The package uses the same RemoteAHVR dependency and requires the sibling LeanCutout tree at [this revision](https://github.com/randogelist/attack-on-stokes/tree/ca1efc6e32c7429c647fbf59e701861cbc5ac5cc). The targeted module is `AHVRRealMini.main`.

## Where completeness enters

For nonempty bounded-above S in ℝ, order S by its inherited order. Given ε > 0, the integers ⌊t/ε⌋ for t ∈ S have a largest value. Choose p ∈ S attaining it. Every t ≥ p in S then satisfies 0 ≤ t − p < ε, so the inclusion S → ℝ is a Cauchy net. The explicit term `Metric.complete_of_cauchySeq_tendsto h` converts h into completeness for Cauchy filters. The net's limit is its least upper bound by monotonicity.

Landau's argument applies this lemma to the set consisting of β and the exponents outside the domain of exponential integrability. This replaces bisection, the named sequence and the separate convergence predicate. The counterfactual witness theorem in r2 is a separate corollary and is omitted.

The arithmetic still enters through the [compact prime estimate](https://github.com/randogelist/attack-on-stokes/blob/ca1efc6e32c7429c647fbf59e701861cbc5ac5cc/LeanCutout/CompilePackets/RemoteAHVR/upstream/RHNative/CompactPrimeError.lean), at primes d ≡ 9239 mod 18480. The proof also uses a nonvanishing quadratic twist, the polar formula for the prime error and [reflection of zeta zeros](https://github.com/randogelist/attack-on-stokes/blob/ca1efc6e32c7429c647fbf59e701861cbc5ac5cc/LeanCutout/CompilePackets/RemoteAHVR/upstream/RHNative/ZeroExclusion.lean). The explicit real hypothesis is already available in Mathlib. The extraction makes no claim that real completeness supplies these arithmetic results or that the imports are axiom-free.

## Local source size

| Source | Lean files | Declarations | Lines | Nonblank lines excluding comments |
| --- | ---: | ---: | ---: | ---: |
| AHVRRealCompleteness r2 | 3 | 20 | 298 | 234 |
| AHVRRealMini | 2 | 5 | 162 | 139 |

The counts exclude dependencies. The two direct external imports are RHNative.CompactPrimeError and RHNative.ZeroExclusion. Through New.Data.DataExist, the former already imports New.Endgame.OneSidedCriterion, which imports New.Endgame.PrimeError and Lib.Analytic.QuadraticTwist.ZeroFreeTwist. The latter imports Mathlib.

## Source and notices

Modified 27 December 2026. The [r2 Landau proof](https://github.com/randogelist/attack-on-stokes/blob/ca1efc6e32c7429c647fbf59e701861cbc5ac5cc/ahvr-real-completeness/AHVRRealCompleteness/Spine/Landau.lean) adapts [PolarLandau](https://github.com/randogelist/attack-on-stokes/blob/ca1efc6e32c7429c647fbf59e701861cbc5ac5cc/LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/Lib/Analytic/Landau/PolarLandau.lean), [OneSidedCriterion](https://github.com/randogelist/attack-on-stokes/blob/ca1efc6e32c7429c647fbf59e701861cbc5ac5cc/LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/New/Endgame/OneSidedCriterion.lean) and [FromCompactArithmetic](https://github.com/randogelist/attack-on-stokes/blob/ca1efc6e32c7429c647fbf59e701861cbc5ac5cc/LeanCutout/CompilePackets/RemoteAHVR/upstream/RHNative/FromCompactArithmetic.lean). The compact GRH source credits Levent Alpöge and Claude. Copyright 2026 Anthropic, PBC. The accompanying LICENSE, NOTICE and ATTRIBUTION.md are retained. The modified proofs pass sequential completeness directly, use the inclusion net for the Landau boundary, and combine the fixed-modulus calculation with the final reflection step.
