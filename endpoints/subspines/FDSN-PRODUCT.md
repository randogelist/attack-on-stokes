# FDSN-PRODUCT · FDSN_COMPACT_TRANSVERSE_PRODUCT_OPERATORS_AND_ENERGY

**B-Tier status.** Derived on the registered inputs.

**Target.** A product-domain lemma for D×Tᵐ, with D the unit T³ or ℝ³, m≥0 and transverse Haar mass 0<V<∞. Pullback and zero extension of velocity components commute with the pressure-form residual, divergence and trace, and multiply total kinetic energy and integrated dissipation by V.

**Hypotheses.** Use a smooth pressure-form base solution with its own integrability, physical operators and viscosity, product metric and product measure. Lift U(t,x,y)=(u(t,x),0), P(t,x,y)=p(t,x), F(t,x,y)=(f(t,x),0). No singular seed, family theorem or dimension-dependent uniqueness is needed.

### S1

**The lifted pressure-form residual is the zero-extended base residual.**

On D×Tᵐ take U=(u∘pr₁,0), P=p∘pr₁ and F=(f∘pr₁,0), with D=T³ or ℝ³. Horizontal derivatives pull back and vertical derivatives vanish. Advection contains no vertical velocity. Thus divergence and the horizontal residual pull back, the vertical residual is zero, and initial trace is preserved.

### S2

**Kinetic energy and integrated dissipation acquire exactly the transverse volume.**

The squared velocity and gradient norms depend only on x∈D. Apply Tonelli to each nonnegative integrand with Haar mass V on Tᵐ, then integrate in time. The factors are V for both squared quantities. Normalized Haar gives V=1, including m=0.

### S3

**Force support and cofinal speed witnesses transfer through the product.**

A zero base time slice remains zero. Spatial support lifts from K to K×Tᵐ, compact when K is compact. A blowup witness at (t,x) lifts to (t,x,y₀) for any fixed y₀. On an infinite-volume transverse ℝᵐ with m>0 the same nonzero constant lift has infinite kinetic energy.

**Scope of the conclusion.** The calculation supplies the compact-transverse product operators and integrals for a given base solution. Its native charts and product-measure identifications still require formalization. Competitor uniqueness is separate.

[Registered assignment](https://github.com/randogelist/attack-on-stokes/blob/057d76e9dd64511f79dba0885e917434f01d892b/parallel-bridge-workflow/stage_1/FDSN-PRODUCT.txt) · [divergence](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/SingularClosure/Contracts.lean#L60) · [laplacian](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/SingularClosure/Contracts.lean#L68) · [convection](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/SingularClosure/Contracts.lean#L72) · [unitProductMeasure_probability](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CoordinateAverageOrthogonal.lean#L65) · [integral_unitCube_productMeasure](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CoordinateAverageOrthogonal.lean#L85)
