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

<!-- begin: local Lean endpoint chain -->
## Local Lean endpoint chain

- [`divergence`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/SingularClosure/Contracts.lean#L60) (def). Native spatial divergence traces coordinate derivative components in three dimensions.
- [`laplacian`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/SingularClosure/Contracts.lean#L68) (def). Native spatial Laplacian sums the second coordinate derivatives in three dimensions.
- [`convection`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/SingularClosure/Contracts.lean#L72) (def). Native 3D convection is the field’s spatial derivative applied to its own velocity.
- [`navierStokesResidual`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/NavierStokesAndEuler/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/R3/ProblemStatement.lean#L57) (def). The pinned whole-space pressure-form residual is uₜ+B(u,u)−νΔu+∇p with ordinary spatial differential operators.
- [`unitProductMeasure_probability`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CoordinateAverageOrthogonal.lean#L65) (instance). The coordinate product of restricted unit-interval volumes is a probability measure in any finite dimension.
- [`integral_unitCube_productMeasure`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CoordinateAverageOrthogonal.lean#L85) (theorem). Identifies integration over the source 3D unit cube with coordinate product-measure integration.

1. [S1](#s1). *Cutout input:* `divergence`, `laplacian`, `convection`, `navierStokesResidual`. The source operators specify which derivatives must be transported. For D×Tᵐ, U=(u∘pr₁,0) has base-direction derivatives pulled back and transverse derivatives zero. Apply this to divergence, pressure, each convection summand and Laplacian, including the zero vertical momentum equations.

2. [S2](#s2). *Cutout input:* `unitProductMeasure_probability`, `integral_unitCube_productMeasure`. The local finite-product measure supplies the unit-mass normalization and the 3D cell change of coordinates. In the native product domain, apply Tonelli to the nonnegative lifted energy and gradient-square densities independent of y; integration in y contributes exactly V.

3. [S3](#s3). *B-Tier deduction.* S1 preserves zero time slices and fixed spatial values. Lift a compact carrier to K×Tᵐ and any speed witness to (x,y₀). S2 over expanding Euclidean transverse balls instead yields infinite energy whenever the base energy is positive.

**Target identity.** N(U,P,F)=(N(u,p,f)∘pr₁,0), ‖U(t)‖₂²=V‖u(t)‖₂² and ∫‖∇U‖₂²=V∫‖∇u‖₂².

**Closure.** The regular local sources supply concrete 3D operators and a finite product measure. The cylinder/torus operator and physical measure adapters are still required; competitor exclusion does not follow from these identities.

### Lean formalization plan

[Lean source for `Spine.Bridges.FDSN_PRODUCT`](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/FDSN_PRODUCT.lean) · conclusion `AttackOnStokes.Bridges.FDSN_PRODUCT.conclusion`.

| Lean proposition | Mathematical obligation | Uses earlier steps |
| --- | --- | --- |
| `step1` | [S1](#s1) The lifted pressure-form residual is the zero-extended base residual. | — |
| `step2` | [S2](#s2) Kinetic energy and integrated dissipation acquire exactly the transverse volume. | — |
| `step3` | [S3](#s3) Force support and cofinal speed witnesses transfer through the product. | — |
<!-- end: local Lean endpoint chain -->
