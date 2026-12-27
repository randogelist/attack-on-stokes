# PhysicalTests and WholeFacts · r12 bridge candidate

[Entry point](main.lean) · [Assembly and analytic inputs](Spine/Assembly.lean) · [26-field crosswalk](Fields.tsv) · [r12 interface](../Deterministic/Spine/Assembly.lean)

The two target statements are `native_time`, for both frequency charts in every dimension d ≥ 2 and positive viscosity, and `main`, which constructs `Nonempty PhysicalTests ∧ WholeFacts` from `AnalyticData`. The construction retains the actual `PhysicalTests` witness for the selected flow. This source makes no claim that `AnalyticData` is inhabited. All proof statuses here refer to the prepared source, pending a native Lean check.

## Field coverage

The ID assignments follow the [r12 reference revision](https://github.com/randogelist/attack-on-stokes/tree/79ba336807247805535c0fae11bc24c9f51d4c3a/PriorityBase/MMSMPhysical/MMSMPhysical/LocalNative/Deterministic). Each row in the crosswalk identifies the inputs used by the individual clause. A constructor that packages several clauses can take additional arguments.

| Route | Count | Fields |
|---|---:|---|
| Native construction using existing r12 premises | 4 | P07, P08, P15, P16 |
| Derivation from explicit analytic data | 16 | P01–P06, P09, P10, P12, P14, P17–P19, W04–W06 |
| Supplied directly | 6 | P11 pressure mean, P13 whole transform, P20 divergence, W01 density, W02 slice bounds, W03 pressure defect |

## Dependency order

| Paper step | Candidate and remaining work |
|---|---|
| BX01–02 | [Flux](Spine/Flux.lean) lifts the ordered product two orders at a time. The same rate works at all spatial orders. [Prefix](Spine/Prefix.lean) derives a finite quadratic bound. No sharp constant is asserted. |
| BX03 | [Clock](Spine/Clock.lean) uses the backward quartic clock and the integrating factor on a bounded frequency band. The integral identity includes both endpoints. The derivative is taken in the interior. |
| BX04 | The density of vector Laplacian tests in the full physical L² space remains an input. |
| BX05–08 | The whole transform, datum lift, both fixed readouts and both static force identities remain to be constructed. [Readout](Spine/Readout.lean) uses the transform and datum inversion to obtain the initial trace and its laws. |
| BX09–10 | [Readout](Spine/Readout.lean) proves joint smoothness by evaluating a lowered translation operator on higher spatial orders. A single strong time supplies the relative derivative, including the right derivative at zero. |
| BX11 | [Periodic](Spine/Periodic.lean) uses a summable pressure formula, continuity and coefficient identities. Integration of each mode identifies the vector primitive before differentiation. |
| BX12–13 | [Prefix](Spine/Prefix.lean) uses bounded all-order velocity lifts on every compact prefix, decoder agreement and a Gram identity. The physical force follows from the static equation and W02. The same operator reads velocity and force in [Decoder](Spine/Decoder.lean). |
| BX14 | W03 is a local harmonic pressure-defect test. The construction of the physical force uses W02 independently of W03. |
| BX15–16 | [Decoder](Spine/Decoder.lean) controls every order by a finite band and a one-order tail. Force continuity retains the physical continuity hypothesis. The pressure trace uses P18 on a longer prefix under the stipulated velocity derivative. |
| BX17 | [Assembly](Spine/Assembly.lean) builds both records. The downstream equivalence still quantifies over Laws and uses quantum exclusion at the profile of the same selected analysis. |

## Remaining analytic inputs

The ten fields of [AnalyticData](Spine/Assembly.lean) group several obligations. A field count does not measure the mathematical work left.

| Input | Required evidence |
|---|---|
| transform | Whole-space inverse, finite charge, divergence, first-order condition and coefficient recovery for each core state |
| datum | A continuous real-linear lift of solenoidal Schwartz data into the smooth core with pointwise inversion |
| modes | Pressure coefficients including the zero mode and projected momentum for every periodic classical competitor |
| torusObs, wholeObs | Linear velocity and bilinear pressure readouts on translated states, pressure mean on the torus and divergence in whole space |
| torusForce, wholeForce | Static momentum for a lifted rate satisfying the specified lowered equation |
| fourier | A bounded decoder and pullback with the prescribed composite, agreement on the core and spatial prefix lifts for arbitrary Euclidean data |
| dense | Density of the Laplacian test class |
| loc | Slice bounds and the local pressure-defect pairing |

No assumption here certifies an unconditional MMSM conclusion. A successful native work check would apply only to the statements at the exact submitted revision.
