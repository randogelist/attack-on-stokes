# AHVRRealCompleteness

Static PreLean candidate for Lean 4.33.0. No new native build, kernel check or axiom listing has been performed.

The package is laid out as a sibling of `LeanCutout` at the root of [attack-on-stokes](https://github.com/randogelist/attack-on-stokes/tree/dd9defb7309f77e13f9002b906707cc4a5ddb317/). The dependency in `lakefile.toml` is the project's existing RemoteAHVR package. The archive contains only this new package and its documentation. The full arithmetic dependencies remain in the project.

## Entry points

- `AHVRReal.main` has type `CX_COMPLETENESS_R → _root_.RiemannHypothesis`. Sequential completeness supplies a limit for the explicit Cauchy sequence.
- `AHVRReal.wx01` states the contrapositive witness with a measure and an exponent. It uses the restricted convergence statement by contradiction.
- `AHVRReal.witness_cauchy` is independent of the analytic part. Its premises are the initial bounds on the associated cut.
- `AHVRReal.cutLUB` turns a limit into the required least upper bound.
- `IsPolar.landauViaCuts` uses that upper bound at the point where the compact argument applies real completeness.

The theorem statements appear in `AHVRRealCompleteness/main.lean`. The paper proof specifies the actual measure in terms of the prime error. The Lean counterfactual conclusion quantifies over measures and does not expose a formula for the selected auxiliary prime. It uses classical case distinctions, including on upper bounds of the divergence set.

## Provenance and modifications

Source revision `dd9defb7309f77e13f9002b906707cc4a5ddb317`, branch main. The source of the compact GRH dependency credits Levent Alpöge and Claude. The compact edition is copyright 2026 Anthropic, PBC. The accompanying LICENSE, NOTICE and ATTRIBUTION.md are retained from that edition.

1. `Spine/Cuts.lean` introduces the sequential statement, bisection and the convergence cut.
2. `Spine/Landau.lean` adapts [PolarLandau](https://github.com/randogelist/attack-on-stokes/blob/dd9defb7309f77e13f9002b906707cc4a5ddb317/LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/Lib/Analytic/Landau/PolarLandau.lean#L84-L154) and [OneSidedCriterion](https://github.com/randogelist/attack-on-stokes/blob/dd9defb7309f77e13f9002b906707cc4a5ddb317/LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/New/Endgame/OneSidedCriterion.lean#L23-L36). The new proof routes the least upper bound through the bisection limit. It passes the resulting assumption through the [fixed-modulus specialization](https://github.com/randogelist/attack-on-stokes/blob/dd9defb7309f77e13f9002b906707cc4a5ddb317/LeanCutout/CompilePackets/RemoteAHVR/upstream/RHNative/FromCompactArithmetic.lean#L10-L55).
3. The final reflection lemma comes from [ZeroExclusion](https://github.com/randogelist/attack-on-stokes/blob/dd9defb7309f77e13f9002b906707cc4a5ddb317/LeanCutout/CompilePackets/RemoteAHVR/upstream/RHNative/ZeroExclusion.lean). The essential prime estimate comes from [CompactPrimeError](https://github.com/randogelist/attack-on-stokes/blob/dd9defb7309f77e13f9002b906707cc4a5ddb317/LeanCutout/CompilePackets/RemoteAHVR/upstream/RHNative/CompactPrimeError.lean). No final RH or GRH theorem is called in the new proof text. This is a static observation about the prepared text, not an audit of every transitive dependency.
4. `Proof.md` describes the mathematical proof. Its last section on the integrated estimate is a further paper reduction.

The comparison with revision `f69695f1ddb77f9ebf18c1a96d356a485b5d1889` used direct text equality for CompactPrimeError.lean, PrimeError.lean, PolarLandau.lean, ZeroFreeTwist.lean, OneSidedCriterion.lean and RHInterchange.lean.
