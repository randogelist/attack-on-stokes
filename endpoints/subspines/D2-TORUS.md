# D2-TORUS · ARITHMETICAL_CINF_SIGMA_DIMENSIONAL_PERIODIC

**B-Tier status.** Derived on the registered inputs.

**Target.** For every finite d≥2 on the unit torus, construct a real Fréchet-linear equivalence between smooth mean-zero solenoidal fields and rapidly decreasing constrained prime-index coefficients, with Fourier synthesis as inverse and the signed convection convolution transported by the same map.

**Hypotheses.** Use Haar probability and the character exp(2πi k·x). Fix d distinct primes. Set G_d to their multiplicative subgroup in the positive rationals. Coefficients vanish at 1, satisfy b(g⁻¹)=conj b(g), and valuation(g)·b(g)=0, with all polynomially weighted ℓ¹ moments finite.

### S1

**Prime valuations reindex each Fourier mode bijectively and transport the linear constraints.**

Fix distinct p₁,…,p_d and e(k)=∏p_j^{k_j}. Unique prime valuations give v(e(k))=k, v(gh)=v(g)+v(h), v(g⁻¹)=−v(g). With b_{e(k)}=â(k), zero mean gives b₁=0, reality gives b_{g⁻¹}=conj b_g, and divergence gives v(g)·b_g=0.

### S2

**The transform is a real Fréchet-linear equivalence onto the constrained rapidly decreasing sequences.**

Let p_m(b)=Σ(1+|k|)^m|b_{e(k)}|. Applying (1−Δ)^N under the Haar coefficient integral bounds p_m by C‖(1−Δ)^N u‖∞ whenever 2N>m+d. Conversely each partial derivative of order r of Σ_k b_{e(k)}exp(2πik·x) converges uniformly and is bounded by (2π)^r p_r. Hermitian pairing makes the synthesis real, and the zero and transverse modes give zero mean and divergence. Haar orthogonality under this absolutely convergent sum recovers every b; uniqueness of Fourier coefficients recovers u.

Uses [S1](#s1).

### S3

**The same identification preserves Sobolev energies and the sign of the physical equation.**

Parseval with Haar probability gives ‖u‖²Ḣʳ=Σ_{g≠1}(4π²|v(g)|²)^r|b_g|². Differentiating the second factor of (u·∇)u gives 2πi v(r); summing h r=g yields ∂ₜb_g=−ν4π²|v(g)|²b_g−2πi P_{v(g)}Σ_{hr=g}(b_h·v(r))b_r for g≠1. Absolute moments justify the reindexing. For g=1 each product has v(r)=−v(h) and transversality kills it.

Uses [S2](#s2).

**Scope of the conclusion.** The pinned Emperor identity supplies the three-dimensional normalization and exact native Fréchet statement. The finite-d argument above is a paper construction. A typed general-d inverse, seminorm comparison and signed convection transport remain to be implemented. This coordinate result by itself establishes no NSE admission.

[Registered assignment](https://github.com/randogelist/attack-on-stokes/blob/057d76e9dd64511f79dba0885e917434f01d892b/parallel-bridge-workflow/stage_1/D2-TORUS.txt) · [ANALYTICAL_EMPORER_IDENTITY](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2/file_000000005dd881f4a0f1e42ed9fb77e0-v1/src/AnalyticalEmporerIdentity.lean#L22) · [physical_moment_summable](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/LatticeMoments.lean#L209) · [physical_coeff_solenoidal](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/DimensionInitial.lean#L312) · [field_coeff](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/PhysicalFourierSynthesis.lean#L46) · [field_contDiff](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/PhysicalFourierSynthesis.lean#L275)
