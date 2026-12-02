# D2-EUCLID · ARITHMETICAL_CINF_SIGMA_DIMENSIONAL_EUCLIDEAN

**B-Tier status.** Derived on the registered inputs.

**Target.** For finite d≥2, identify the real H∞ solenoidal core on R^d with the projective intersection of transverse, Hermitian weighted L² spaces over Lebesgue frequency space, with equality of the calibrated Sobolev norms at each order. State the distinct Schwartz-space version when using the native Euclidean datum.

**Hypotheses.** Use Lebesgue frequency measure, the unitary Fourier transform with phase 2πx·ξ and physical weight 1+4π²|ξ|². All frequency conditions hold almost everywhere. Reality is conjugate reflection, transversality is ξ·b(ξ)=0. Negative-order conclusions use the corresponding distribution space.

**Bridge inputs.** `WR05C-L1`.

### S1

**Plancherel realizes each real solenoidal Hᵐ(Rᵈ) as a closed constrained weighted L² space.**

Use the unitary transform with forward phase exp(−2πix·ξ). For w(ξ)=1+4π²|ξ|², the squared Bessel potential norm is exactly ∫w^m|b|². Conjugation of the physical field corresponds to b(ξ)↦conj b(−ξ); the Fourier transform of its distributional divergence is 2πi ξ·b. Inverse Plancherel therefore takes Hermitian, transverse b back to a real solenoidal field. Equalities are a.e.

### S2

**Intersecting all orders gives an equivalence of Fréchet spaces and smooth representatives.**

The transforms and their inverses agree at every integer order because they are restrictions of the same L² transform. For any multi-index of length r and an integer m>r+d/2, Cauchy–Schwarz bounds ∫|ξ|ʳ|b| by (∫|ξ|²ʳw^{-m})¹ᐟ²‖w^{m/2}b‖₂. Each differentiated inverse Fourier integral therefore converges absolutely and defines a continuous derivative. Equality of each defining Fourier seminorm gives continuity in both directions.

Uses [S1](#s1).

### S3

**The native angular test and the Schwartz version have precise additional conventions.**

In ModifiedNSE.Euclidean the angular variable is q=2πξ, angularFourier(q)=b(q/(2π)), and inverseVolumeFactor=(2π)^{-d}. Changing variables brings weighted norms back to the cycle-frequency formula. On Schwartz space the Fourier transform preserves all joint frequency derivatives and polynomial weights; Hermitian and transverse Schwartz spectra give precisely the solenoidal real Schwartz data. The all-order weighted L² description alone only imposes spatial Sobolev regularity.

Uses [S1](#s1).

**Scope of the conclusion.** Paper construction using the dimension-generic linear Fourier input. A native adapter must implement the a.e. real/vector inverse and reconcile the angular measure. A countable dictionary of approximants is distinct from this full continuum-frequency coefficient model.

[Registered assignment](https://github.com/randogelist/attack-on-stokes/blob/057d76e9dd64511f79dba0885e917434f01d892b/parallel-bridge-workflow/stage_2/D2-EUCLID.txt) · [hermitian_fourier_complexify](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/RealFourier.lean#L238) · [exists_fourier_complexify_iff_hermitian_eq](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/RealFourier.lean#L261) · [Datum](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Euclidean.lean#L77)
