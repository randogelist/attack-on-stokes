# D4-WIENER-READOUT · GGH readout of the periodic Wiener solution

**B-Tier status.** Derived on the registered inputs.

**Target.** For each smooth admissible periodic datum with ν above its Fourier threshold, lift the imported ordinary global solution to a strict GGH representative with readout exactly a at every finite T.

**Hypotheses.** Use the native unit Tⁿ theorem at the same datum, fixed viscosity, normalization and finite horizon. Assume the completed periodic graph, response and reference density in the chosen metric.

**Bridge inputs.** `D4-WIENER`, `M4.1T`, `M4.2T`, `M4.5T`.

$$
\nu>\Theta_d(a)\quad\Longrightarrow\quad\forall T>0\ \exists w_T\text{ strictly admitted},\qquad \pi(w_T)=a\quad(\mathbb T^d).
$$

### S1

**The single Wiener solution supplies a critical periodic graph hit on any closed finite horizon.**

Fix d≥2, ν>Θ_d(a), and the native velocity/pressure (U,p) from D4-WIENER. For a desired [0,T] use its ClassicalOn witness at T+1, since the source interval is [0,T+1). Compactness of [0,T]×Tᵈ bounds all required derivatives. Smoothness, zero mean and solenoidality then place U in the identified Stokes graph; U(0)=a.

### S2

**The forcing in the Stokes coordinates has the required sign and chart inversion gives strictness.**

Project the physical equation to remove ∇p, so S_T U=(a,−P div(U⊗U)) and F(U)=Ea. For the registered periodic response/reference metric choose a smooth center v near U with t=‖R_v‖‖Q‖‖U−v‖<1/8 by density and inverse stability. Setting h=U−v gives R_v(Ea−F(v))=h−R_vQ(h,h), so the strict chart gauge is at most 4(t+t²)<1. When the smooth reference class contains this exact restricted $U$, choosing $v=U$ gives $h=0$ and chart gauge zero. Density supplies the preceding proof for a specified smaller dense family of references.

Uses [S1](#s1).

### S3

**The correction recovers the same a at the same ν on every finite horizon.**

Taking ξ=a−tr(v) makes tr(v)+ξ=a exactly, and the chart gives the corresponding calibrated graph hit. Repeat with restrictions of the one ordinary global U. This yields a strict finite-horizon representative for every T at this ν.

Uses [S2](#s2).

**Scope of the conclusion.** Paper consequence on the registered periodic graph, normalization, two-sided response and allowed reference class. Native identifications between ClassicalOn, the graph and the strict chart remain to be implemented. Union over viscosities cannot serve as fixed-viscosity admission.

[Registered assignment](https://github.com/randogelist/attack-on-stokes/blob/057d76e9dd64511f79dba0885e917434f01d892b/parallel-bridge-workflow/stage_5/D4-WIENER-READOUT.txt) · [regular_above_fourier_threshold](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/PhysicalViscosityMonster.lean#L38) · [GGH_REFERENCE_APPROXIMATION_OF_INVERSE_DENSITY](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/Spine/M07/RegularRepresentation.lean#L372)

<!-- begin: local Lean endpoint chain -->
## Local Lean endpoint chain

- [`regular_above_fourier_threshold`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/PhysicalViscosityMonster.lean#L38) (theorem). For each admissible periodic datum, gives global physical regularity at any prescribed viscosity strictly above Θ_d(a).
- [`Regular`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Periodic.lean#L53) (def). Requires a single physical velocity and pressure solving ClassicalOn at every positive horizon.
- [`ClassicalOn`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Periodic.lean#L41) (structure). Gives exact initial trace, joint smoothness on [0,T), equation, solenoidality and zero velocity/pressure means.
- [`mode_balance`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/PhysicalPressure.lean#L148) (theorem). Physical Laplacian, pressure-gradient and convection terms balance the signed projected Fourier RHS for solenoidal spectra.

1. [S1](#s1). *Cutout input:* `regular_above_fourier_threshold`, `Regular`, `ClassicalOn`. Choose the one physical pair before T. Apply ClassicalOn to T+1 in order to bound derivatives on the entire compact cylinder [0,T]×Tᵈ, recover U(0)=a and obtain membership in the registered critical graph.

2. [S2](#s2). *Cutout input:* `ClassicalOn`, `mode_balance`. Project the ordinary physical momentum equation to obtain trace a and residual −P div(U⊗U); the native Fourier balance fixes the sign. Through M4.1T/M4.2T/M4.5T, expand the quadratic at a close smooth center v to bound the strict gauge by 4(t+t²)<1. If U itself is an allowed center, v=U gives zero defect.

3. [S3](#s3). *Cutout input:* `Regular`. Take the trace correction a−tr(v). S2 then gives the strict representative with exact readout; repeat at every finite T for the same source solution and the same ν.

**Target identity.** On Tᵈ, ν>Θ_d(a) ⇒ ∀T>0 ∃ a strict chart w_T with π(w_T)=a, on the registered periodic graph and reference inputs.

**Closure.** Local declarations give the physical data and sign. The strict chart identity uses the separately registered periodic graph, response and reference dossier; the local viscosity theorem alone has ordinary physical Regular as its conclusion.

### Lean formalization plan

[Lean source for `Spine.Bridges.D4_WIENER_READOUT`](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D4_WIENER_READOUT.lean) · conclusion `AttackOnStokes.Bridges.D4_WIENER_READOUT.conclusion`.

| Lean proposition | Mathematical obligation | Uses earlier steps |
| --- | --- | --- |
| `step1` | [S1](#s1) The single Wiener solution supplies a critical periodic graph hit on any closed finite horizon. | — |
| `step2` | [S2](#s2) The forcing in the Stokes coordinates has the required sign and chart inversion gives strictness. | [S1](#s1) |
| `step3` | [S3](#s3) The correction recovers the same a at the same ν on every finite horizon. | [S2](#s2) |
<!-- end: local Lean endpoint chain -->
