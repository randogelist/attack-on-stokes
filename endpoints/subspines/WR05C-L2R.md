# WR05C-L2R · Euclidean Stokes on bounded frequency bands

**B-Tier status.** Derived on the registered inputs.

**Target.** For n≥2 solve the bounded-band Euclidean Stokes problem and establish the unshifted energy identity for the inhomogeneous scale with estimates independent of the band.

**Hypotheses.** Use Lebesgue frequencies and m=1+4π²|ξ|², real solenoidal data and L²-time forcing. Each retained band is an infinite-dimensional Hilbert space.

**Bridge inputs.** `WR05C-L1`.

### S1

**The Euclidean bounded-band problem is a Bochner ODE even though the band has infinite rank.**

On P_R=1_{λ≤R} with m=1+λ, A is bounded and exp(±νtA) are bounded on each finite interval. The absolutely continuous primitive of exp(νqA)P_Rf(q), multiplied by exp(−νtA), has derivative P_Rf−νAu_R and trace P_Ra. Scalar even real multipliers preserve both Fourier constraints.

### S2

**The forcing square controls the unshifted derivative and the high-frequency dissipation.**

Set E_r=‖u_R‖_r², K=E_s−E_(s−1) and G_t=E_s(0)+ν⁻¹∫₀ᵗ‖P_Rf‖²_(s−1). The cross term 2 Re⟨u′_R,Au_R⟩_(s−1)=K′ gives K(t)+ν⁻¹∫‖u′_R‖²_(s−1)+ν∫‖Au_R‖²_(s−1)=G_t−E_(s−1)(0).

Uses [S1](#s1).

### S3

**An independent primitive estimate supplies the low frequencies with no inverse Laplacian.**

The time primitive and weighted Cauchy–Schwarz give E_(s−1)(t)≤(1+νt)[E_(s−1)(0)+ν⁻¹∫₀ᵗ‖u′_R‖²_(s−1)]. Add K(t) and use the square identity to get E_s(t)≤(1+νt)G_t. As ‖u_R‖²_(s+1)=‖Au_R‖²_(s−1)+2E_s−E_(s−1), integration yields ν⁻¹∫‖u′_R‖²_(s−1)+ν∫‖u_R‖²_(s+1)≤(1+νT)²G_T.

Uses [S2](#s2).

**Scope of the conclusion.** All estimates are uniform in R. The band contains positive-measure neighborhoods of zero. Division by λ there would lose the low-frequency control.

[Registered assignment](https://github.com/randogelist/attack-on-stokes/blob/057d76e9dd64511f79dba0885e917434f01d892b/parallel-bridge-workflow/stage_2/WR05C-L2R.txt) · [norm_fourier_eq](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L89) · [_root_.Continuous.integral_hasStrictDerivAt](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L656) · [integral_comp_comm](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean#L69)
