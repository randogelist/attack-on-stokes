# D4-WIENER · PERIODIC_ALL_DIMENSIONAL_WIENER_REGULARITY_INPUT

**B-Tier status.** Derived on the registered inputs.

**Target.** Supply the established sufficient periodic Wiener class in every finite d≥2: Θ_d(a)<ν implies a physical global classical solution of the unforced equation. For admissible a, union over positive viscosities is the whole smooth datum class. This row provides an independent input to dimensional admission.

**Hypotheses.** Use the unit-torus ModifiedNSE.Periodic.Admissible contract. The source defines Θ_d(a)=(d+1)∑ᵢ∑ₖ(1+‖k‖₁)^d|âᵢ(k)|. This is a strong Fourier moment, with a different scale and constant from CH01 and the D4 critical seminorm.

### S1

**Each smooth admissible periodic datum has a finite explicit viscosity threshold.**

Use Haar probability and the source moment Θ_d(a)=(d+1)Σ_iΣ_k(1+‖k‖₁)^d|â_i(k)|. Smooth coefficient decay makes the sum finite and nonnegative. At ν*=1+Θ_d(a), regular_at_witness obtains a single Fourier-synthesized physical velocity and normalized pressure solving the ordinary equation from a on every finite interval.

### S2

**The witness yields a physical solution at every fixed ν>Θ_d(a).**

Let s=ν−Θ_d(a)>0 and b=a/s. Fourier linearity gives Θ_d(b)=Θ_d(a)/s, hence s(1+Θ_d(b))=ν. If (u,p) solves at the witness viscosity for b, the pair (s u(s t),s²p(s t)) has datum a and viscosity ν, as all time, convection and pressure terms scale by s². This is the scaling in regular_above_fourier_threshold.

Uses [S1](#s1).

### S3

**The viscosity union and the guaranteed fixed-viscosity ray are different quantified consequences.**

For each smooth admissible a choose ν*; conversely the Regular contract at a positive viscosity yields admissibility at t=0. Thus the union of these regularity sets is the periodic smooth admissible class. At a prescribed ν the sufficient ray consists of amplitudes c with |c|Θ_d(a)<ν, since Θ_d(ca)=|c|Θ_d(a). If Θ_d(a)=0 the inequality holds for every c.

Uses [S2](#s2).

**Scope of the conclusion.** This source guarantees ordinary physical solvability on the finite-dimensional unit torus. It gives no conclusion at threshold equality and identifies no maximal fixed-ν class. GGH readout requires D4-WIENER-READOUT; the critical Sobolev radius and whole-space cases have their own hypotheses.

[Registered assignment](https://github.com/randogelist/attack-on-stokes/blob/057d76e9dd64511f79dba0885e917434f01d892b/parallel-bridge-workflow/stage_1/D4-WIENER.txt) · [viscosityThreshold](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/ViscosityUnion.lean#L85) · [C](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/WienerConvolution.lean#L25) · [regular_at_witness](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/PhysicalViscosityMonster.lean#L28) · [regular_above_fourier_threshold](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/PhysicalViscosityMonster.lean#L38) · [monster_theorem_regular_all_dimensions](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/PhysicalViscosityMonster.lean#L45) · [viscosityThreshold_scale](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/PhysicalThresholdRay.lean#L12)

<!-- begin: local Lean endpoint chain -->
## Local Lean endpoint chain

- [`wienerWeight`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/LatticeMoments.lean#L19) (def). Defines the physical torus lattice weight (1+Σ_j|k_j|)^m.
- [`initialMoment`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/ViscosityUnion.lean#L68) (def). Defines the componentwise all-mode weighted absolute Fourier sum at order d.
- [`C`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/WienerConvolution.lean#L25) (def). Fixes the native convolution prefactor C(d)=d+1.
- [`viscosityThreshold`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/ViscosityUnion.lean#L85) (def). Defines the sufficient viscosity threshold as C d times the native weighted initial moment.
- [`physical_moment_summable`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/LatticeMoments.lean#L209) (theorem). An admissible unit-Tᵈ datum has summable weighted absolute Fourier coefficients at every natural order, componentwise.
- [`regular_at_witness`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/PhysicalViscosityMonster.lean#L28) (theorem). Builds a single global classical periodic velocity and normalized pressure at ν=1+Θ_d(a) via a Galerkin tower.
- [`viscosityThreshold_scale`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/PhysicalThresholdRay.lean#L12) (theorem). Exact real-amplitude homogeneity Θ_d(c a)=|c|Θ_d(a).
- [`regular_scale`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/PhysicalScaling.lean#L70) (theorem). At positive factor r the physical scaling sends (ν,b) to (rν,r b) and preserves ordinary global regularity.
- [`regular_above_fourier_threshold`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/PhysicalViscosityMonster.lean#L38) (theorem). For each admissible periodic datum, gives global physical regularity at any prescribed viscosity strictly above Θ_d(a).
- [`monster_theorem_regular_all_dimensions`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/PhysicalViscosityMonster.lean#L45) (theorem). The union over positive viscosities of periodic regularity sets equals the full class of smooth admissible data, in every finite dimension.

1. [S1](#s1). *Cutout input:* `wienerWeight`, `initialMoment`, `C`, `viscosityThreshold`, `physical_moment_summable`, `regular_at_witness`. Insert the order-d lattice weight and C(d)=d+1 in the threshold. Absolute moment summability ensures a finite value at each smooth admissible datum. The explicit viscosity 1+Θ_d(a) supplies one global physical pair.

2. [S2](#s2). *Cutout input:* `viscosityThreshold_scale`, `regular_scale`, `regular_above_fourier_threshold`. Fix ν>Θ_d(a), set r=ν−Θ_d(a) and b=a/r. Homogeneity gives r[1+Θ_d(b)]=ν. The physical transformation (u,p)↦(r u(rt),r²p(rt)) applied at b gives the original datum at this prescribed ν.

3. [S3](#s3). *Cutout input:* `viscosityThreshold_scale`, `monster_theorem_regular_all_dimensions`. Use the witness separately for each datum in the viscosity union. For a prescribed ν keep its value fixed while varying amplitude c, obtaining the guaranteed segment |c|Θ_d(a)<ν, including every c when Θ_d(a)=0.

**Target identity.** Θ_d(a)=(d+1)Σ_iΣ_k(1+‖k‖₁)^d|â_i(k)|, Θ_d(a)<ν ⇒ Regular_ν(a), and ⋃_{ν>0}{a:Regular_ν(a)}=Admissible(Tᵈ).

**Closure.** The fixed-ν sufficient class and the viscosity-union statements have separate direct local theorems. Neither supplies a sharp threshold, critical Sobolev ball or exact GGH readout.

### Lean formalization plan

[Lean source for `Spine.Bridges.D4_WIENER`](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D4_WIENER.lean) · conclusion `AttackOnStokes.Bridges.D4_WIENER.conclusion`.

| Lean proposition | Mathematical obligation | Uses earlier steps |
| --- | --- | --- |
| `step1` | [S1](#s1) Each smooth admissible periodic datum has a finite explicit viscosity threshold. | — |
| `step2` | [S2](#s2) The witness yields a physical solution at every fixed ν>Θ_d(a). | [S1](#s1) |
| `step3` | [S3](#s3) The viscosity union and the guaranteed fixed-viscosity ray are different quantified consequences. | [S2](#s2) |
<!-- end: local Lean endpoint chain -->
