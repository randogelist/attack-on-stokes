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
