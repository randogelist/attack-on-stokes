# Lean preparation for the M01–M09 implementation bridges

Start with [B05 · Finite variational packet](B05.md). For one fixed operator, residual and finite library, prove the finite-coordinate optimizer and substitute it into the existing score bound. This gives a first theorem with a concrete conclusion and a short import path. Uniform control of packets along an entire orbit is a later obligation.

Each row opens a proof brief with hypotheses, a proposed theorem, registered endpoints, import modules, source declarations, remaining work and an acceptance check. The edge column uses the implementation numbering from the [edge register](../../endpoints/EDGE_REGISTER.txt).

| Bridge | Implementation edges | Output for the next proof |
| --- | --- | --- |
| [B01 · Native graph calibration](B01.md) | M01 | Graph equality is equivalent to the unforced PDE with the prescribed trace. |
| [B02 · Linearized response](B02.md) | M01 → M02 | Construct the two-sided response inverse at a fixed reference. |
| [B03 · Prime-band tangent libraries](B03.md) | M01 → M03 | Construct finite path-space projections that converge strongly to the identity. |
| [B04 · Dual Gram operators](B04.md) | M02/M03 → M04 | Derive the tangent–response identities, including the kernel term. |
| [B05 · Finite variational packet](B05.md) | M03/M04 → M06 | Compute the best score in one chosen finite library. |
| [B06 · HVR/QQRH spectral mass bound](B06.md) | M04 → M05 → M06 | Transfer a uniform spectral mass bound to a finite packet score. |
| [B07 · Directional response bound](B07.md) | M02/M04 → M06 | Transfer a uniform inverse bound along residuals to a finite score. |
| [B08 · Normal-flow closure](B08.md) | M06 | Use the uniform score on a global certificate orbit to obtain a target hit. |
| [B09 · Conditional native root assembly](B09.md) | M01/M03/M04/M06 → M07 | Combine a hit and native uniqueness for the same datum and horizon. |
| [B10 · Globalization](B10.md) | M07 → M08 | Glue compatible finite-horizon solutions, or splice a prefix to an admitted tail. |
| [B11 · Critical Stokes calibration](B11.md) | M01 → M02 | Realize the Stokes isometry and the Duhamel product on the physical spaces. |
| [B12 · Strict critical response admission](B12.md) | M02/M03/M04 → M07 | Turn a strict response bound into a critical graph hit. |
| [B13 · Heat-budget admission](B13.md) | M02 → M07 | Read an unmodified solution from a trajectory inside the closed budget. |
| [B14 · Layered strict admission](B14.md) | M03/M05 → M07 | Prove strict time-averaged admission and the future-cost identity. |
| [B15 · Critical-to-safe graph](B15.md) | M01/M07 | Lift an admitted critical solution with smooth trace to the safe graph. |
| [B16 · Critical continuation and restart](B16.md) | M07 → M08 | Glue a critical-route prefix to a compatible global continuation. |
| [B17 · Universal critical witness coverage](B17.md) | M09 | Construct a witness for every prescribed smooth datum. Open. |

Each brief links to its Lean `conclusion`. The [source index and optional build target](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/README.md) also cover the public subbridges. [B05 source](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/B05.lean) · [B17 source](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/B17.lean)

## How the proofs fit together

- **Finite-packet route.** [B01](B01.md) fixes the physical graph and uniqueness. [B03](B03.md) supplies the finite libraries. The variational identity in [B05](B05.md) uses the tangent calculation from [B04](B04.md) and can be formalized before its full pseudoinverse and spectral calculus. For [B08](B08.md), supply a global orbit in certificate time and one positive score bound valid along it. A direct finite bound, the spectral estimate in [B06](B06.md), or the directional estimate in [B07](B07.md) with its approximation hypothesis can supply the bound. [B09](B09.md) combines the resulting target hit with uniqueness on the fixed physical horizon.
- **Critical admission.** [B11](B11.md) calibrates the critical Stokes graph. [B12](B12.md) uses strict response admission. [B15](B15.md) lifts its critical solution to the safe graph. [B13](B13.md) provides another route when a modified physical trajectory has a closed heat budget and a proved readout into the target graph. [B14](B14.md) refines the boundary case by a time average.
- **Global continuation.** [B10](B10.md) can assemble cofinal compatible horizons directly by uniqueness. A single prefix instead needs an independently admitted continuation from the same trace, as detailed for the critical route in [B16](B16.md). The QFB gluing source in the cutout has periodic three-dimensional hypotheses.
- **Coverage.** [B17](B17.md) asks for a critical witness for every smooth datum in every registered context. An individual witness, a conditional assembly theorem, or the retraction equivalence leaves that quantifier open. Critical constructions begin in dimension three. Dimension two has a separate adapter obligation.

## Reading the identifiers

The 17 **B** identifiers name implementation bridges. The **E** identifiers link to their registered endpoint statements. The 79 **SP** identifiers in the Spine packet select individual Lean declarations with `#check`. The table on each bridge lists selectors only for the declarations it cites. A dash means that declaration has no individual selector in this packet. The 69 public subbridge assignments have a separate set of [proof dossiers](../../endpoints/subspines/README.md) and their own schedule. [Spine selector manifest](../../LeanCutout/CompilePackets/Spine/endpoints.json) · [Source endpoint refinements](../ENDPOINTS.json) · [Public subbridge schedule](../../parallel-bridge-workflow/README.md)

These are B-Tier preparation records. The acceptance check describes what the future native proof must establish. A declaration lookup alone leaves that obligation open.
