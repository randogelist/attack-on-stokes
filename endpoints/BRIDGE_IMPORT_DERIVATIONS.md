# B-Tier bridge derivations from the pinned imports

The [active dimensional schedule](DIMENSIONAL_BRIDGE_GRAPH.md) gives the current execution prerequisites. The 48 target statements and the original direct links below provide the contract baseline.

At [Batch 68](https://github.com/randogelist/attack-on-stokes/tree/9b6ec709e19b2aa56b9166269a58d09647e65f1d), all seven periodic FDSN roots have their 263 project modules available against the pinned Mathlib revision. This register follows 47 canonical bridges and the required CH01 characterisation through their source declarations to their mathematical conclusions. The 45 required and three optional targets carry open native proof status.

[Machine-readable rows and source catalog](BRIDGE_IMPORT_DERIVATIONS.json) · [Canonical target list](MAIN_FRONTIER.json) · [Import closure](../LeanCutout/FDSN_NATIVE_GAUGE_IMPORT_CLOSURE.json) · [Netcup evidence](../docs/FORMALIZATION.md)

The 48 arguments reference 84 distinct declarations in 45 Lean files. Selected declarations from the 263-module periodic FDSN closure occur in 12 rows (EH03, M9.1, M9.2, M9.3, M9.4, M9.5, M9.7, M9.8, M10.1, M10.2, M10.3, M10.5). Several of those rows use a periodic result as input to a proposed extension. Their remaining obligations identify the required transfer.

| Scope | Required | Optional |
| --- | ---: | ---: |
| [Common unforced theorem](#common-unforced-theorem) | 22 | 0 |
| [Shared terminal support](#shared-terminal-support) | 8 | 0 |
| [Forced equations](#forced-equations) | 14 | 0 |
| [Small-data characterisation](#small-data-characterisation) | 1 | 0 |
| [Optional threshold link](#optional-threshold-link) | 0 | 3 |

## Two deductions from the bridge hypotheses

For **M6.6**, let $F$ be the Borel set of accessible endpoints in a finite-dimensional real section $V$, with $0\notin F$. M6.4 gives countable intersections with each positive ray. For each fixed $x$, the set of $r\in[1,2]$ for which $rx\in F$ has length zero. Tonelli and dilation of Lebesgue measure $\mu$ give

$$0=\int_1^2\mu\{x:rx\in F\}\,dr=\left(\int_1^2 r^{-\dim V}\,dr\right)\mu(F).$$

The factor in parentheses is finite and strictly positive. Hence $\mu(F)=0$, even if the ray endpoints exist. The native application still requires the Borel endpoint construction in M6.5.

For **M9.2**, write $D_pu=\partial_tu-\nu\Delta u+(u\cdot\nabla)u+\nabla p$ and set $c(u,h)=D_p(u+h)-D_pu$. At fixed pressure and viscosity,

$$c(u,h)+c(u+h,k)=c(u,h+k).$$

Thus the additive group of admissible zero-trace corrections acts by $(u,f)\mapsto(u+h,f+c(u,h))$ on the forced graph. Two velocities are in the same orbit precisely when their difference is an allowed correction. The periodic residual source supplies the correction formula. M9.8 records the extra terms that appear when a transverse cutoff is introduced in Euclidean space.

## Common unforced theorem

### M4.1 · GGH_NATIVE_STOKES_HILBERT

**Hypotheses.** Fix ν,T>0, s=n/2−1 and real solenoidal data (a,f) in H^s × L²_t H^(s−1). Use the physical multiplier λ of −Δ. Start with smooth Fourier cutoffs and smooth time forcing. The scalar source requires a differentiable primitive.

For a frequency ξ, set y(t)=exp(−νλt)[â+∫₀ᵗ exp(νλr)f̂(r)dr]. Apply the energy inequality to differences and integrate with weight (1+λ)^s to bound sup_t‖z‖²_H^s + ν∫‖z‖²_H^(s+1) by 2 exp(2νT)(‖Δa‖²_H^s+ν⁻¹‖Δf‖²_L²H^(s−1)). Here z is the trajectory difference and Δa, Δf are the input differences. The equation gives Cauchy time derivatives. Completeness and testing against smooth functions preserve the weak equation and strong trace. Zero inputs give uniqueness. Thus u↦(u(0),u_t+νAu) is onto and isometric in the graph norm ‖u‖²_X=‖u(0)‖²_H^s+ν⁻¹‖u_t+νAu‖²_L²H^(s−1), which transports the Hilbert structure from the product.

**Remaining work.** Implement the Fourier/Bochner limit and weak derivative, separate real and imaginary parts, respect solenoidality and torus zero mean, and prove the Euclidean integral version of the finite-sum estimate with low frequencies retained. No inverse for the nonlinear graph is used.

[GGH_STOKES_FORCED_MODE_CONSTRUCTION](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M06/ScalarDecay.lean#L295) · [GGH_FINITE_SPECTRAL_STOKES_DIFFERENTIAL](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M06/ScalarDecay.lean#L183) · [GGH_STOKES_INHOMOGENEOUS_ENERGY_BUDGET](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M06/ScalarDecay.lean#L234)

### M4.2 · GGH_NATIVE_DUHAMEL_RESPONSE

**Hypotheses.** Use the linear Stokes realization at fixed T. Put V=H^(s+1/2), K_u=Q(u,·)+Q(·,u), where Q is the signed symmetric retarded Stokes image of the projected convection. Use orthogonal time cuts in initial/forcing coordinates, carrying the trace in the first block.

Interpolating L∞_t H^s with L²_t H^(s+1) gives L⁴_t V. For the product V·V→H^s, a low/high shell pair costs at most 2^(k/2) before the high input weight. Comparable high shells k contributing to output j≤k+O(1) carry 2^((n−1)(j−k)), summable for n≥2. Divergence and Leray then give convection in L²_t H^(s−1). With local constant C, partition ∫‖u‖_V⁴ so C‖u‖_L⁴(I;V)≤1/2 per cell. Causality makes K_u lower triangular. If K_u=D+P with ‖D‖≤1/2 and m cells, ((I−D)⁻¹P)^m=0. The finite sum gives both inverse laws and ‖R_u‖≤2∑_{j=0}^{m−1}(2‖P‖)^j. On a bounded X_T ball, m and ‖P‖≤‖K_u‖+1/2 have uniform upper bounds.

**Remaining work.** Realize the fractional shell estimates for both domains, identify the retarded map and prove the local block estimate with one interval-independent constant. Implement graph-coordinate cuts, their orthogonal energy splitting, and the layer-uniform count.

[GGHOrthogonalCausalCuts](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L672) · [GGH_FINITE_CELL_DECOMPOSITION_OF_ORTHOGONAL_CUTS](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L811) · [GGH_LINEARIZED_INVERSE_OF_FINITE_CELLS](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L625)

### M4.3 · GGH_NATIVE_BOUNDED_LAYER_CONTINUATION

**Hypotheses.** Take M4.1–M4.2 at fixed T, the two-sided inverse of L_z=I−Q(z,·)−Q(·,z) bounded by K_M whenever ‖z‖≤M, and native uniqueness and critical-to-strong readout in the stated class.

For F(x)=x−Q(x,x), m=(u+v)/2 and d=u−v, bilinearity gives F(u)−F(v)=L_m d exactly. If F(u_j)=heat(a_j) and ‖u_j‖≤M, then ‖u_i−u_j‖≤K_M‖a_i−a_j‖ by the isometric heat injection. Data convergence gives a graph-norm limit u with F(u)=heat(a). For a perturbation b of a, solve h=R_u heat(b−a)+R_u Q(h,h) by the strict contraction criterion. H→0 as b→a. At u=0 this gives the open small-data neighborhood. These arguments give bounded-layer continuation and local continuity through the calibrated readout.

**Remaining work.** Supply the native layer-uniform K_M, graph-hit/ordinary-solution identification, uniqueness and smooth limiting readout. A pointwise bound on each inverse does not control midpoints of a sequence.

[criticalDuhamelGraph_add](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M01/CriticalStokes.lean#L84) · [criticalResponse_fixedPoint](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M02/CriticalFixedPoint.lean#L15) · [GGH_LINEARIZED_INVERSE_OF_FINITE_CELLS](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L625)

### M4.4 · GGH_NATIVE_HORIZON_ADAPTER

**Hypotheses.** For a fixed datum a, take a cofinal family of finite horizons with native trajectories, restriction preserving the equation and trace, and uniqueness on common intervals. The imported physical gluing sources concern smooth periodic 3D data with normalized pressure.

Choose T_j increasing to infinity. For each t choose j with t<T_j and set U(t)=u_j(t). Restriction uniqueness at min(T_i,T_j) makes this independent of j and identifies U on every compact subinterval, so the equation, trace and local regularity pass to U. The periodic 3D alternative fixes one original Leray–Hopf path v and a maximal smooth front with τ_Q(a)<T_max. Choose τ_Q(a)<δ<η<T_max. Equality of both normalized classical pairs on their overlap gives a single smooth splice at η with the original trace.

**Remaining work.** Construct compatible restriction and native uniqueness in each dimension and domain. Globalization uses a cofinal family for that datum, or a separately established strict cutoff overlap for the 3D alternative.

[initial_front_restrict](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L29) · [initial_classical_front_unique](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L135) · [maximal_front_tail_gluing_of_leray_hopf](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/MaximalTailGluing.lean#L66)

### M4.5 · GGH_SMOOTH_CORE_CALIBRATION

**Hypotheses.** Use the onto linear Stokes graph from M4.1. On the periodic 3D critical spaces the imported coefficient isometry sends Sobolev norm to a weighted ℓ² norm. On the general domain use its calibrated Fourier counterpart.

Approximate the graph coordinates (a,f) by smooth (a_j,f_j). Symmetric torus truncations preserve reality, solenoidality and zero mean. In Euclidean space first cut to annuli away from zero, approximate by smooth compactly supported coefficients there, symmetrize and project by the smooth Leray symbol on each annulus. Time-smooth the forcing in L². Set v_j=Stokes⁻¹(a_j,f_j). Then tr(v_j)=a_j and ‖v_j−u‖²_X=‖a_j−a‖²+ν⁻¹‖f_j−f‖², which gives smooth reference and datum density. For smooth a one can keep a_j=a to preserve its trace exactly.

**Remaining work.** Prove weighted approximation, the solenoidal projection and physical smoothness on both domains, including the time endpoints of the reference class. The density concerns Stokes trajectories.

[criticalSobolevRepr](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpaces.lean#L194) · [criticalHeat_normSq_split](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M01/CriticalStokes.lean#L54) · [GGHSmoothReferenceDense](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L364)

### M3.1 · GGH_EXACT_GRAPH_REGULARITY

**Hypotheses.** M4.1 identifies Stokes coordinates S_Tu=(tr u,u_t+νAu). M4.2 gives the native signed Duhamel product and invertible L_z on the graph. Use actual translation-equivariant operators and native interval restriction. D≥2, s=d/2−1.

Soundness gives F(u)=Ea. Applying S_T gives tr u=a and u_t+νAu+P div(u⊗u)=0. Recover pressure from the spatial multiplier −ξᵢξⱼ/|ξ|² on uᵢuⱼ, with zero mode fixed. The critical product gives p∈L²Hˢ. If v is a second graph hit then 0=F(u)−F(v)=L_{(u+v)/2}(u−v), proving uniqueness in that class. For spatial shifts τ_h, τ_hu is the same local inverse branch applied to Eτ_h a. Differentiating for smooth a gives all spatial derivatives and then time derivatives by the PDE. For rough a, iterate this argument from positive good Hˢ⁺¹ time slices for smoothing away from zero.

**Remaining work.** Prove the actual Stokes/trace identification, critical product, translation inverse, positive-time restriction and compatible pressure gauge on each domain. The imported physical equation is scoped to its supplied periodic LocalSobolevFlow.

[GGH_REGULAR_REPRESENTATION_SOUND](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L73) · [criticalDuhamelGraph_add](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M01/CriticalStokes.lean#L84) · [LocalSobolevFlow.physical_equation](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L250)

### M3.2 · GGH_REGULARITY_HORIZON_COMPATIBILITY

**Hypotheses.** At fixed a,ν obtain actual M3.1 graph hits on a cofinal sequence Tₙ→∞, with native restriction and uniqueness. Alternatively obtain a prefix and an independently matching smooth tail in the periodic 3D contract.

For t<Tₙ,Tₘ restrict both solutions to the shorter interval. They solve the same equation at a, so uniqueness identifies the velocities and a fixed gauge identifies pressures. Define u(t)=uₙ(t) using any Tₙ>t. On every compact interval it is the restriction of one native solution. All local PDE, trace and regularity statements therefore pass to u. On the prefix–tail route equality on an overlap identifies both germs across the join. The imported gluing theorem requires the same Leray–Hopf path and its strict cutoff/lifetime hypotheses.

**Remaining work.** Provide cofinal same-datum availability or the independently calibrated tail and overlap. Prove native restriction in each domain. The imported front theorems use their own periodic 3D predicates.

[initial_front_restrict](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L29) · [initial_classical_front_unique](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L135) · [maximal_front_tail_gluing_of_leray_hopf](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/MaximalTailGluing.lean#L66)

### M1.1 · GGH_SMOOTH_READOUT_RESTRICTION

**Hypotheses.** Fix ν,T, the native critical graph F(u)=u−Q(u,u), heat lift E, and the smooth core S. Assume M3.1 equates graph regularity with the physical regular domain Dᶜ, bounded two-sided linearized inverses at exact hits, and smooth graph-reference density in M4.5.

Restrict witnesses by the final readout π(w)∈S, allowing a critical correction at a smooth reference v. Soundness gives π(w)∈Dᶜ∩S. Conversely, for a∈Dᶜ∩S with exact solution u, inverse stability and density give v near u with βᵥ bounded. Writing h=u−v gives Rᵥ(F(u)−F(v))=h−RᵥQ(h,h). For t=βᵥ‖h‖<1/8 the admission gauge is at most 4(t+t²)<9/16<1. Take correction a−tr v. Its readout is exactly a, hence π(W∞)=Dᶜ∩S.

**Remaining work.** Instantiate the inverse, density and ordinary PDE readout on the same native graph. Smoothness of the reference center alone does not ensure the final readout is smooth.

[GGH_REGULAR_REPRESENTATION_SOUND](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L73) · [GGH_REGULAR_REPRESENTATION_APPROX](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L87) · [GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L419)

### M1.2 · GGH_QUOTIENT_RETRACTION_SURJECTION

**Hypotheses.** M1.1 gives a surjective readout π:W∞→D, where D=Dᶜ∩S, and a certified seed d₀∈D is fixed.

Declare w∼w′ when their readouts agree. Each d∈D determines a single class independently of the chosen preimage, so e:W∞/∼→D is bijective. Let P(a)=a on D and P(a)=d₀ off D, taking values in D. Define Γ=e⁻¹∘P. For q∈W∞/∼ the ambient datum a=e(q) lies in D and Γ(a)=q. In fact Γ⁻¹(q) is the singleton {e(q)} away from the seed class, while the seed class has fibre {d₀}∪(S∖D).

**Remaining work.** Construct the native smooth-readout subtype, seed and quotient. The total retraction is set-theoretic and its definition does not provide a decision procedure for membership in D.

[GGH_REGULAR_REPRESENTATION_QUOTIENT](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L210) · [GGH_REGULAR_RETRACTION](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M09/RegularRetraction.lean#L24) · [GGH_REGULAR_RETRACTION_SURJ](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M09/RegularRetraction.lean#L35)

### M2.1 · GGH_SMOOTH_QUOTIENT_READOUT

**Hypotheses.** Use the native surjection π:W∞→D at the same fixed horizon, and include D into S by the actual initial datum.

Define π̄([w])=π(w) as an S-valued map. If π̄([w])=π̄([v]), subtype extensionality makes the D-valued readouts equal, hence w∼v and [w]=[v]. Its range lies in D by soundness. For d∈D take a witness w over d to obtain d=π̄([w]). Thus π̄ factors as the quotient bijection e followed by the injection D↪S, with image exactly D.

**Remaining work.** Identify the quotient's D with physical regular smooth data at the same ν,T. Equality of raw chart data or a topology on their quotient is unnecessary for this set-level conclusion.

[GGHReadoutSetoid](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L200) · [gghQuotientReadout](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L204) · [GGH_REGULAR_REPRESENTATION_QUOTIENT](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L210)

### M2.2 · GGH_EXACT_ADMITTED_READOUT

**Hypotheses.** Take Γ=e⁻¹∘P, π̄=ι∘e, where ι:D↪S, e is the smooth-readout quotient bijection and P fixes D.

Cancelling e∘e⁻¹ gives π̄Γ=ιP. Its value equals a whenever a∈D by the retraction law. Conversely, π̄Γ(a)=a places a in the range of ι, hence a∈D. As endomaps of S, (π̄Γ)²=π̄Γ, because its image lies in D. This characterizes D as the fixed-point set and shows the exact identity on D is independent of the fallback seed.

**Remaining work.** Register the native typed inclusions and commuting readout identity. Returning a seed trajectory for an outside input certifies the seed alone.

[GGHRegularRetraction](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M09/RegularRetraction.lean#L18) · [GGH_REGULAR_RETRACTION_IDEMPOTENT](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M09/RegularRetraction.lean#L41) · [GGH_REGULAR_REPRESENTATION_QUOTIENT](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L210)

### M2.3 · GGH_ADMITTED_INJECTIVITY

**Hypotheses.** Assume the native data retraction P:S→D, the quotient bijection e and Γ=e⁻¹∘P. No full-coverage hypothesis is used for the admitted restriction.

On D, Γ∘ι=e⁻¹, giving a bijection D→W∞/∼ with inverse e. On all S, Γ is injective exactly when P is. A hypothetical a∉D and b=ιP(a) are distinct, yet P(b)=P(a), forcing a collision. If D=S the retraction law makes ιP the identity, so Γ is injective. This proves ambient injectivity ⇔ D=S without deciding either side.

**Remaining work.** Instantiate the chosen native P and its admitted subtype. A proof of universal ambient injectivity would additionally need exact coverage, which is the terminal constructive question.

[GGH_INJECTIVITY_IFF_CLOSURE](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M09/RegularRetraction.lean#L51) · [GGH_RETRACTION_COLLISION](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M09/RegularRetraction.lean#L74) · [GGH_REGULAR_REPRESENTATION_QUOTIENT](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L210)

### M5.1 · GGH_SMOOTH_SOLENOIDAL_FRECHET_LIE

**Hypotheses.** Use S as the real, solenoidal intersection of a countable cofinal Sobolev scale, with periodic zero mean or Euclidean H∞. The inclusions identify the same distributions, and each required safe order has the physical Sobolev multiplication estimate.

A sequence Cauchy in all seminorms has compatible limits in each complete Sobolev level, yielding a limit in S since divergence and periodic mean are closed conditions. For r>d/2, ‖[h,k]‖_{Hʳ}≤Cᵣ‖h‖_{Hʳ⁺¹}‖k‖_{Hʳ⁺¹} gives joint continuity. Divergence of the bracket equals h·∇div k−k·∇div h, and on the torus the bracket is a difference of periodic divergences with integral zero. As differential operators [h·∇,k·∇]=[h,k]·∇. Commuting three such operators and testing local coordinate functions gives Jacobi for vector fields.

**Remaining work.** The imported product is on its lift domain with q≥6 and the transverse criterion has its own 3D L² scope. Transport the estimates and identify the complete smooth core and bracket in each requested dimension/domain.

[productHq_norm](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/Euler/SobolevProduct.lean#L56) · [productHq_ae](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/Euler/SobolevProduct.lean#L62) · [solenoidal_iff_fourier_transverse](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L271)

### M5.2 · GGH_NATIVE_SMOOTH_ATLAS_RESPONSE

**Hypotheses.** On every safe level Fᵣ is the same quadratic equation under the distributional inclusions. Lᵣ,u has bounded inverse, Eᵣ lifts the exact trace, and native uniqueness and persistence give Dʳ=Dˢ∩Hʳ.

For an admitted solution u=U(a), the exact expansion gives Lᵤw=Eh+Q(w,w). The levelwise inverse theorem gives a smooth local branch and Jₐ=DU(a)=Lᵤ⁻¹E. Since tr Q=0 and tr E=I, tr Jₐ=I. Uniqueness identifies the branches on D∞=Dˢ∩S and the inclusion maps identify their iterated derivatives. Difference quotients converge in each defining seminorm. The levelwise jointly continuous iterated derivatives then give Bastiani smoothness in the projective limit. Trace is the inverse on Jₐ(S), and the critical inverse supplies its bounded Hilbert extension.

**Remaining work.** Construct the actual all-level Stokes cuts, open charts and their commuting inclusions. The imported Sobolev tower realizes compatible fields once supplied. It does not prove differentiable dependence on the datum.

[criticalDuhamelGraph_add](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M01/CriticalStokes.lean#L84) · [GGH_LINEARIZED_INVERSE_OF_ORTHOGONAL_CUTS](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L866) · [smoothField_realization](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/Euler/OrdinarySobolevTower.lean#L61)

### M5.3 · GGH_TRANSPORTED_TANGENT_LIE_METRIC

**Hypotheses.** M5.1 gives the continuous smooth-core bracket. M5.2 gives Jₐ:S→gₐ with inverse trace and a bounded critical extension, in the calibrated graph inner product.

For x,y∈gₐ set [x,y]ₐ=Jₐ[tr x,tr y]. Then adₐ(Jₐh)=Jₐ ad(h) tr, so conjugation transfers Jacobi and the adjoint representation identity, and continuity follows in the smooth fibre topology. For the metric set gₐ(h,k)=⟨Jₐh,Jₐk⟩_X. The heat/zero-trace norm split gives gₐ(h,h)=‖h‖²+‖Jₐh−Eh‖²≥‖h‖², and boundedness of Jₐ supplies the upper bound. Thus the metric is positive definite and induces the critical Hilbert norm up to equivalence while remaining weak on the smooth Fréchet core.

**Remaining work.** Realize the native tangent chart, its trace inverse and the smooth bracket. Continuity of the transported bracket is claimed only in the smooth tangent topology.

[criticalHeat_normSq_split](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M01/CriticalStokes.lean#L54) · [GGH_LINEARIZED_INVERSE_OF_ORTHOGONAL_CUTS](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L866)

### M6.1 · GGH_SMOOTH_REFERENCE_HILBERT_DENSITY

**Hypotheses.** At fixed T assume the physical Stokes map L is an onto isometry from X_T to the weighted datum/forcing sum H_c ⊕ Y_T. Smooth solenoidal data S and smooth compatible forces C are dense in their respective factors. Assume L⁻¹(S × C) consists of allowed smooth reference paths, with the indicated traces.

For u with Lu=(a,f), choose a_j∈S and f_j∈C with each coordinate error < ε/2 in its weighted norm. Then v_j=L⁻¹(a_j,f_j) has ‖v_j−u‖²=‖a_j−a‖²+‖f_j−f‖²<ε². For f=0 take f_j=0. The bounded projection P=E tr fixes exactly E(H_c), since tr E=I. Thus E(H_c)=ker(I−P) is closed and closure E(S)=E(H_c), while all smooth reference paths fill X_T in closure.

**Remaining work.** Realize the weighted coordinate isometry, smooth solenoidal forcing core, and Stokes smooth lift on each claimed domain. GGHSmoothReferenceDense specifies the required approximation property.

[CriticalStokesData](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M01/CriticalStokes.lean#L25) · [criticalHeat_normSq_split](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M01/CriticalStokes.lean#L54) · [GGHSmoothReferenceDense](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L364)

### M6.2 · GGH_LOCAL_TANGENT_HILBERT_DENSITY

**Hypotheses.** At an exact hit u assume the bounded native trace, tr E=I, tr Q(v,w)=0, and a bounded two-sided inverse R_u for L_u=I−Q(u,·)−Q(·,u). S is dense in H_c.

Since tr L_u=tr, composition with R_u gives tr R_u=tr. Put J=R_u E. Then tr J=I and P=J tr satisfies P²=P with range J(H_c)=ker(I−P). The range is closed. For any h_j∈S tending to h, ‖Jh_j−Jh‖≤‖J‖‖h_j−h‖. Hence closure J(S)=J(H_c), with the inverse bound ‖h‖≤‖tr‖‖Jh‖.

**Remaining work.** Identify J with the derivative of the actual solution chart and its image with the stated tangent fibre. The finite-cut inverse anchor requires physical causal cuts at u.

[CriticalStokesData](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M01/CriticalStokes.lean#L25) · [gghLinearized](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L29) · [GGH_LINEARIZED_INVERSE_OF_ORTHOGONAL_CUTS](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L866)

### M6.3 · GGH_ADMITTED_SMOOTH_DATA_DENSITY

**Hypotheses.** Fix an admitted critical datum a with unique physical graph hit u. Assume the graph is F(u)=u−Q(u,u), heat E is bounded, L_u=DF(u) has bounded inverse R, and S is dense in H_c.

For a_j∈S tending to a set b_j=RE(a_j−a) and β=‖R‖‖Q‖. Eventually 4β‖b_j‖<1. The quadratic fixed-point bound gives h_j=b_j+RQ(h_j,h_j) with ‖h_j‖≤2‖RE‖‖a_j−a‖. Applying L_u and expanding the graph gives F(u+h_j)=Ea_j. Uniqueness identifies these solutions with U(a_j), giving admitted smooth data converging to a and convergence to U(a) in graph norm with the displayed rate.

**Remaining work.** Calibrate the inverse, exact graph predicate, uniqueness and smooth-data regularity in each native context. Density is relative to the admitted critical set and its trajectories.

[criticalResponse_fixedPoint](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M02/CriticalFixedPoint.lean#L15) · [criticalDuhamelGraph_add](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M01/CriticalStokes.lean#L84) · [GGHGraphRegular](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L50)

### M6.4 · GGH_OPEN_RADIAL_COMPONENTS_COUNTABLE

**Hypotheses.** Let D be the open exact admitted set in the stated data topology. Fix a smooth unit direction θ and define Oθ={t∈ℝ : exp(t)θ∈D}. Radial composition is continuous.

Oθ is open. Each connected component is an open interval, allowing infinite ends. Enumerate the rationals once and attach to each component the least index of a rational in it. Disjointness makes this assignment injective, including the two possible unbounded intervals. Taking the two finite endpoints of each interval gives a countable radial endpoint set. Isolated holes may be endpoints of two intervals and need only be counted once.

**Remaining work.** Instantiate native openness and the interval-component description. The finite-interval countability lemma supports the bounded case. Rational indexing handles unbounded endpoints uniformly.

[isPreconnected_connectedComponentIn](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean#L538) · [Set.PairwiseDisjoint.countable_of_Ioo](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean#L631) · [GGHGraphRegular](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L50)

### M6.5 · GGH_ACCESSIBLE_ENDPOINTS_BOREL

**Hypotheses.** In a finite-dimensional linear section V, the set O={(θ,t): exp(t)θ∈D} is jointly open in the product of its unit sphere and ℝ. For each q∈ℚ, work on the open direction set O_q where (θ,q)∈O.

Let α_q,β_q be the extended endpoints of the component containing q. For s≥q, β_q>s iff {θ}×[q,s]⊂O. Compactness gives a direction neighborhood where that inclusion persists. For s<q the inequality is automatic. This makes β_q lower semicontinuous. Reversing the inequalities gives upper semicontinuity of α_q. The finite graph t=β_q is the countable intersection over rational s of the Borel tests (t>s) iff (β_q>s). The same test with < handles α_q, including the exclusion of infinite endpoints. Union over q and transport by the log-polar homeomorphism onto V∖{0}.

**Remaining work.** Build the extended endpoint functions and tube argument on the open anchor subtypes, then transport their relative Borel graphs to the ambient section.

[LowerSemicontinuous.measurable](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean#L685) · [UpperSemicontinuous.measurable](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean#L648)

### M6.6 · GGH_FINITE_SECTION_NULL_FRONTIER

**Hypotheses.** Fix a finite-dimensional real linear section V of dimension d≥1 with Lebesgue measure μ. Let F⊂V∖{0} be the Borel accessible endpoint set from M6.5, which is countable along each positive ray by M6.4.

Average dilations on [1,2]. The Borel set B={(x,r)∈V×[1,2]: rx∈F} has countable r-sections at x≠0 and an empty r-section at 0. Tonelli in both orders therefore gives 0=∫₁² μ({x:rx∈F}) dr. The Haar preimage identity gives μ({x:rx∈F})=r^(−d)μ(F)≥2^(−d)μ(F) for every r in the interval. Its length is one, so μ(F)=0, also allowing μ(F)=∞ in the initial comparison. This bypasses the sphere measure and its normalization.

**Remaining work.** Instantiate restricted Lebesgue measure on [1,2], measurable scalar multiplication and the two product-measure orders. The argument applies to accessible endpoints in finite linear sections only.

[_root_.Set.Countable.measure_zero](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Typeclasses/NullSingletonClass.lean#L58) · [measure_prod_null](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean#L399) · [addHaar_preimage_smul](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L352)

### M6.7 · GGH_NULL_FRONTIER_UNBOUNDED_WITNESSES

**Hypotheses.** At fixed T let a_* be an accessible endpoint, hence outside the open D. At native exact graph hits assume two-sided inverses R_u with ‖R_u‖≤M_B whenever ‖u‖≤B. Heat E and bilinear Q are bounded and calibrated.

If an admitted sequence a_j→a_* had a subsequence with ‖u_j‖≤B, set b=R_uj E(a_*−a_j) and β=‖R_uj‖‖Q‖. Then 4β‖b‖≤4M_B²‖Q‖‖E‖‖a_j−a_*‖<1 eventually. The fixed-point correction at that single u_j constructs a graph hit for a_*, contradiction. Thus every such sequence satisfies ‖u_j‖→∞. In fact the open ball with radius (4M_B²‖Q‖‖E‖)⁻¹ around any datum on that layer lies in D when the denominator is positive. M6.6 supplies the separate section-nullity claim.

**Remaining work.** Establish the response bound uniformly on physical bounded layers and identify native graph hits with exact admission. Smooth convergence must imply convergence in the critical norm. No choice of singular datum is needed.

[criticalResponse_fixedPoint](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M02/CriticalFixedPoint.lean#L15) · [criticalDuhamelGraph_add](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M01/CriticalStokes.lean#L84) · [GGHGraphRegular](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L50)

## Shared terminal support

### DU01 · GGH_MISSING_DATUM_FIRST_OBSTRUCTION

**Hypotheses.** Let D be open at fixed horizon and let A≠0 be smooth with A∉D. Assume native small-data admission on an initial segment tA, 0≤t<δ. In calibrated quadratic coordinates the zero reference gives such a segment from 4‖Q‖ t‖EA‖<1.

The set K={t∈[0,1]: tA∉D} is a nonempty closed subset of a compact interval and excludes a neighborhood of 0. Its minimum t_* therefore satisfies 0<t_*≤1. Every 0≤t<t_* is admitted and t_*A is missing. In the log coordinate along θ=A/‖A‖ the initial interval has finite right endpoint log(t_*‖A‖). Later re-entry on the same ray does not change this first endpoint.

**Remaining work.** Realize openness in the chosen native topology and the small-data core for each context. This locates an obstruction conditionally on a missing target.

[criticalResponse_fixedPoint](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M02/CriticalFixedPoint.lean#L15) · [criticalDuhamelGraph](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M01/CriticalStokes.lean#L80) · [connectedComponentIn_subset](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean#L531)

### DU02 · GGH_CONSTRUCTIVE_IFF_NOT_OBSTRUCTIVE

**Hypotheses.** Fix a horizon, its native open admitted set D with small-data core, and a total datum retraction P:S→D fixing D. If phrasing coverage as exact witness readout, assume readout W→D is onto.

DU01 gives S∖D nonempty ⇒ F_acc nonempty. Every finite accessible endpoint is outside D by openness, giving the reverse. If a is missing, P(a) is admitted and differs from a, while P(P(a))=P(a), an explicit collision. If D=S the fixing law makes P the identity after inclusion, hence injective. Thus F_acc=∅ iff D=S iff P is injective. With an onto witness readout this is also equivalent to every a admitting an exact readout.

**Remaining work.** Supply the specified native total retraction and the realized witness readout on D. The fixed-context equivalence leaves the truth of global coverage and obstruction existence open.

[GGH_INJECTIVITY_IFF_CLOSURE](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M09/RegularRetraction.lean#L51) · [GGH_INJECTIVITY_IFF_SMOOTH_ADMISSION](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M09/RegularRetraction.lean#L94) · [GGH_RETRACTION_COLLISION](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M09/RegularRetraction.lean#L74)

### DU03 · GGH_GLOBAL_BRANCH_ASSEMBLY

**Hypotheses.** For the all-horizon route take exact finite-horizon solutions of the same ordinary equation and datum on a cofinal family, with restriction and native uniqueness on overlaps. The displayed source anchors implement periodic-classical interfaces. A QFB shortcut additionally requires an independently supplied tail and compatible prefix at the fixed target horizon.

Select an increasing sequence of available horizons T_n→∞ and set u(t)=u_n(t) for any T_n>t. Restriction plus uniqueness shows independence of n and recovers each local representative on every shorter interval. Every compact time interval is inside a longer member, so local strong regularity, the equation and initial trace pass to the assembled global trajectory. Alternatively, in the scoped periodic QFB interface take a prefix that strictly crosses the target cutoff, identify prefix and tail on a common overlap via the same Leray–Hopf path, then glue there.

**Remaining work.** Construct the restriction and uniqueness identifications for each all-domain native trajectory class, including pressure normalization where needed. For the QFB alternative discharge the same-solution and strict crossover hypotheses at the fixed datum. A moving cutoff along a ray gives no substitute.

[initial_front_restrict](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L29) · [initial_classical_front_unique](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L135) · [maximal_front_tail_gluing_of_leray_hopf](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/MaximalTailGluing.lean#L66)

### EH01 · GGH_NORMALIZED_EHRENFEST_GENERATOR

**Hypotheses.** Fix physical horizon T. On an open admitted segment of a(τ)=exp(τ)θ, θ≠0, assume the actual graph trajectory u is C¹ in τ, F(u)=Ea, F(u)=u−Q(u,u), Q symmetric, E linear and Rᵤ=(DF(u))⁻¹ in the native real Hilbert space.

Differentiate to get Lᵤu′=Ea=F(u), while Lᵤu=F(u)−Q(u,u). Hence u′=u+RᵤQ(u,u). Write ψ=u/‖u‖, P h=⟨ψ,h⟩ψ, G h=RᵤQ(u,h). Differentiating the norm gives ψ′=(I−P)Gψ. With S=(G+G*)/2, A=(G−G*)/2, one has ⟨ψ,Aψ⟩=0 and [S,P]ψ=(I−P)Sψ. Therefore ψ′=Kψ for K=A+[S,P], and K*=−K.

**Remaining work.** Instantiate the two inverse laws and C¹ native solution map at ordinary graph hits. The generator acts in log-amplitude τ at fixed T. Physical-time Galerkin evolution has a different generator.

[criticalDuhamelGraph_add](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M01/CriticalStokes.lean#L84) · [GGH_LINEARIZED_INVERSE_OF_ORTHOGONAL_CUTS](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L866)

### EH02 · GGH_EHRENFEST_EXPECTATION_IDENTITY

**Hypotheses.** Use EH01 on an admitted radial interval, take W fixed bounded self-adjoint in the graph metric and set q=⟨ψ,Wψ⟩. The two sources exhibit inner-product differentiation and a separately scoped pointwise transport commutator.

By the product rule q′=⟨Kψ,Wψ⟩+⟨ψ,WKψ⟩=⟨ψ,(WK−KW)ψ⟩. Substituting ψ′=(I−P)Gψ instead gives q′=2⟨(W−qI)ψ,Gψ⟩. As a sign check, W=I gives zero in both formulas. This calculation needs no derivative of K.

**Remaining work.** Formalize the bounded-operator commutator and the normalized expectation in the native inhomogeneous graph metric. The imported transport identity is pointwise in its own observable and supplies no radial flux estimate.

[normalFlow_pointwise](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M06/NormalFlow.lean#L17) · [normalized_hamiltonian_commutator](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean#L57)

### EH03 · GGH_ARITHMETIC_ESCAPE_EQUIVALENCE

**Hypotheses.** Use actual finite-energy unforced graph hits in dimension n≥2, s=n/2−1, the inhomogeneous Stokes norm and physical λ=4π²|ξ|². Along the admitted data approaching a nonzero endpoint a*, assume strong L² convergence and the ordinary energy inequality from the initial trace.

In initial/forcing coordinates W=(1+λ)^(−(n−1)) changes the squared Sobolev weights to (1+λ)^(−n/2) and (1+λ)^(−(n+2)/2). The forcing weight is integrable (summable on the torus). Fourier Cauchy–Schwarz bounds |B̂(u,u)| by C‖u‖₂‖∇u‖₂. Integrating with the energy inequality bounds E_W=⟨u,Wu⟩ by ‖a‖₂²+C‖a‖₂⁴/ν². The weighted initial norm is continuous on L² and positive at a*, so E_W≥c>0 near a*. Thus c/‖u‖²≤q_W≤C′/‖u‖², and q_W→0 exactly when the graph norm tends to infinity.

**Remaining work.** Match the newly imported periodic positive-time energy law and its trace hypotheses to each graph witness. Formalize the Leray/Fourier convolution estimate and real multiplier across the stated torus and Euclidean domains. The constants here are local near a nonzero endpoint.

[CRITICAL_SMOOTH_NSE_ENERGY_IDENTITY](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/SingularClosure/CriticalSmoothEnergy.lean#L216) · [ENERGY_PHYSICAL_STRONG_INITIAL_TRACE](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/QuasiFeffermanB/EnergyPhysicalTrace.lean#L38)

### EH04 · GGH_EHRENFEST_INFINITE_FLUX_OBSTRUCTION

**Hypotheses.** At an actual finite accessible endpoint, EH03 and bounded-layer closure give q=q_W→0. Orient τ toward the endpoint. Use q locally absolutely continuous and positive, and the prescribed tower weight φ with a positive charge c_j on each band [1/b_(j+1),1/b_j], ∑c_j=∞.

Write x=log(1/q) and ℓ_j=log(b_(j+1)/b_j). The Osgood primitive is explicitly Θ(q)=∑_j c_j clamp((x−log b_j)/ℓ_j,0,1). Only finitely many terms matter on each compact subinterval of the admitted path. The a.e. chain rule on these clipped terms gives (Θ∘q)′=−q′/φ(q), since q′=0 a.e. on each junction level. Thus the proper integral of −⟨ψ,[W,K]ψ⟩/φ(q) equals Θ(q(b))−Θ(q(start)). It tends to +∞ toward the endpoint, as does the integral of the positive part. Reverse the generator sign on a left endpoint.

**Remaining work.** Transfer interval comparison from the imported smooth scalar slab setting to the absolutely continuous clipped primitive and limits of proper integrals. This necessity theorem takes endpoint existence as a hypothesis.

[terminal_le_of_rate_le](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SlabDescent.lean#L17)

### EH05 · GGH_EHRENFEST_OSGOOD_BRANCH_EQUIVALENCE

**Hypotheses.** Assume the fixed-horizon native readout, small-ball admission, openness, bounded-layer continuation, EH01–EH04, and local C¹ dependence on admitted data in the ambient smooth topology. AB63 asks for finite locally bounded K on all nonzero smooth data dominating D(a)=[−Dq(a)[a]]₊/φ(q(a)) at admitted a.

For any nonzero target A start at an admitted small λ₀A (0<λ₀<1). The compact segment [λ₀,1]A gives a finite bound M for K. The charge up to any admitted λ on the initial component is ≤M log(λ/λ₀), so Θ(q(λA))≤Θ(q(λ₀A))+M log(1/λ₀). This excludes q→0 at a first endpoint and hence yields coverage by EH03 and continuation. Conversely, under full coverage and C¹ dependence, q stays positively bounded below near each nonzero datum, its radial derivative is locally bounded, and φ is bounded below on that q-range. Thus K=D works existentially. The retraction equivalence can express the resulting coverage once the native regular set is identified.

**Remaining work.** Give the native continuation and quantifier adapters and produce an independent ambient majorant for the forward application. Full coverage in the converse gives no independent value of M. No physical-time stopped-witness hypothesis is supplied.

[GGH_REFERENCE_INVERSE_STABILITY](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L304) · [GGH_INJECTIVITY_IFF_CLOSURE](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M09/RegularRetraction.lean#L51)

## Forced equations

### M9.1 · FDSN_FORCED_GRAPH_IDENTITY

**Hypotheses.** Fix ν>0, a classical pressure-form forced trajectory (u,p,f), and a smooth solenoidal correction h with h(0)=0. Use the same time derivative and viscosity convention on both sides.

Write B(v,w)=(v·∇)w and Dₚ(v)=∂ₜv−νΔv+B(v,v)+∇p. Expanding Dₚ(u+h)−Dₚ(u) gives ∂ₜh−νΔh+B(u,h)+B(h,u)+B(h,h). Adding this difference to f makes the new equation exact. Linearity preserves divergence and initial trace. Off the closed support of h its germ and every derivative vanish, so the force increment vanishes there.

**Remaining work.** The copied lemmas use periodic 3D operators. The support anchor bounds time support. Transfer their derivatives and the local germ argument to the all-dimensional pressure-form contract, including any spatial support claim.

[native_residual_momentum_on_open_slab](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L117) · [native_divergence_add_zero](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L107) · [tsupport_residualForce_sub_subset](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualLocality.lean#L76)

### M9.2 · FDSN_ADDITIVE_ACTION_AND_FIBRES

**Hypotheses.** Fix p, ν and the initial trace. Let the permitted corrections form an additive space of smooth zero-trace divergence-free fields. Record any support constraints on that space.

For c(u,h)=Dₚ(u+h)−Dₚ(u), cancellation of Dₚ(u+h) gives c(u,h)+c(u+h,k)=c(u,h+k). Thus composition adds parameters, zero is the identity and −h gives the inverse. The velocity component determines h uniquely. Two graph points with velocities u and v share an orbit exactly when v−u is permitted. On the unrestricted fixed-p, same-trace fibre every such difference is permitted.

**Remaining work.** Package the cocycle in the native graph and supply any pressure-gauge quotient map separately. A common initial trace alone gives no transitivity for a support-restricted subgroup.

[residualForce](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L24) · [residualForce_zero_correction](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/JointResidual.lean#L204)

### M9.3 · FDSN_EXPLICIT_REGULAR_WITNESSES

**Hypotheses.** Take n≥2 and a smooth bump β supported in (a,b)⊂(0,∞) with β(t₀)=1. Use zero pressure and the zero initial state.

On the unit torus set u=β sin(2πx₂)e₁. Its convection vanishes because the first component is independent of x₁ and all other velocity components vanish, and its Laplacian is −4π²u. The force is (β′+4π²νβ)sin(2πx₂)e₁. On ℝⁿ choose a scalar bump χ with ∂₁χ nonzero somewhere and let w=(∂₂χ,−∂₁χ,0,…). Mixed partials give div w=0. Taking u=βw gives f=β′w−νβΔw+β²B(w,w). The spatial bump and the time support give finite energy, compactly supported Euclidean forcing and a nonzero global smooth solution from rest.

**Remaining work.** Realize the two explicit fields in the periodic and Euclidean dimension-indexed namespaces. The pinned bump is genuinely scalar and can be reused. The available residual theorem itself uses three-dimensional operators.

[exists_normalized_time_bump](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/TimeBump.lean#L24) · [residualForce](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L24)

### M9.4 · FDSN_PINNED_R3_T3_SINGULAR_SEEDS

**Hypotheses.** Use the pinned external R³/T³ candidate declarations at f9e8bc5 and preserve their viscosity, zero datum, singular time one, forcing and competitor predicates.

The R³ declaration supplies a candidate and excludes GlobalFiniteEnergySolution for that force, with integrated dissipation. The periodic declaration excludes GlobalSmoothSolution and expresses spatial support after intersection with the fundamental cube. To build the periodic Seed, identify the actual derivatives and trace. On [0,t] with t<1 the periodic energy identity gives sup‖u‖₂≤∫₀ᵗ‖f‖₂ from zero datum and 2ν∫₀ᵗ‖∇u‖₂²≤2(∫₀ᵗ‖f‖₂)². Smooth periodic forcing makes these bounds uniform up to one. Passing to the limit supplies energy and dissipation fields required by Seed. Translate cofinal speed growth to witnesses in the unit cube.

**Remaining work.** Prove both typed seed adapters, including the endpoint derivative at t=0, spatial normalization and the R³ seed’s own smoothness/decay clauses. The periodic CompactFutureTimeSupport field bounds the upper time endpoint only. To obtain the required positive gap at zero, return to the compressed R³ candidate used by periodic_corollary: its compact spacetime force support lies in t>0, and spatial periodization preserves that time gap. The external seed declarations remain source inputs pending a matching consumer audit.

[theorem_1_1_with_dissipation](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/NavierStokesAndEuler/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/R3/Theorem.lean#L66) · [periodic_corollary](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/NavierStokesAndEuler/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/PeriodicPaperTheorem.lean#L155) · [Seed](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Contracts.lean#L76)

### M9.5 · FDSN_PERIODIC_ALL_DIMENSIONAL_SUSPENSION

**Hypotheses.** Take a matched periodic 3D seed and n≥3. Give the transverse unit torus its Haar volume V and the product its native pressure-form operators.

Lift u to (u(t,x),0), f to (f(t,x),0), and p to p(t,x) on T³×Tⁿ⁻³. All derivatives in the extra coordinates vanish. The first three component equations are the seed equations and every other equation is 0=0. Fubini multiplies kinetic energy and dissipation by V. Unbounded-speed witnesses persist at any fixed transverse point. A global n-dimensional competitor must agree with the lift on each preterminal compact time slab if the appropriate classical uniqueness estimate holds there, contradicting smoothness at the compact blowup core.

**Remaining work.** Implement the product-domain operators and finite-volume integrals. Establish uniqueness for the chosen n-dimensional competitor class or restrict the exclusion to competitors for which equality with the lift has been proved.

[periodic_corollary](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/NavierStokesAndEuler/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/PeriodicPaperTheorem.lean#L155) · [CofinalVelocityBlowup](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Contracts.lean#L70)

### M9.6 · FDSN_R3_CYLINDRICAL_TRANSFER

**Hypotheses.** Take the R³ seed with its finite-energy competitor class and transverse compact torus of volume 0<V<∞. Require sufficient product-domain regularity and decay for any comparison.

On ℝ³×Tᵐ the constant transverse extension gives the same componentwise PDE as on ℝ³. Tonelli gives ‖U(t)‖₂²=V‖u(t)‖₂² and ∫‖∇U‖₂²=V∫‖∇u‖₂². Force, trace and compact-core blowup pull back along the first projection. Taking ℝᵐ as transverse factor makes the squared norm infinite at any time with positive seed energy, by integration over expanding balls.

**Remaining work.** Construct the cylinder adapter and prove preterminal uniqueness in the chosen finite-energy competitor class on that cylinder. The 3D FDSN_R3 family is conditional on its own Seed and gives no unrestricted product-domain competitor exclusion.

[theorem_1_1_with_dissipation](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/NavierStokesAndEuler/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/R3/Theorem.lean#L66) · [FDSN_R3](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSNR3/Main.lean#L32)

### M9.7 · FDSN_PREFIX_SINGULAR_FAMILIES

**Hypotheses.** Fix an admitted seed and a preterminal restart 0<s<T*. Let h be a nonzero smooth solenoidal field supported in a compact subinterval of (0,s), with spatial localization or decay as the domain requires.

For λ∈ℝ set uλ=u+λh and fλ=f+λ(∂ₜh−νΔh+B(u,h)+B(h,u))+λ²B(h,h). The entire tail (uλ,fλ) equals (u,f) from s onwards, preserving each cofinal blowup witness. Every λ has the same initial trace, and distinct λ give distinct velocities. If two resulting forces agreed, native preterminal uniqueness for their common force and trace would force the velocities to agree on the prefix. In the concrete periodic phase family the copied source instead exhibits an unequal projected Fourier force coefficient under its nonzero-mode hypotheses.

**Remaining work.** Transport the prefix and admissibility conditions in each target domain. For an arbitrary prefix prove the claimed class of uniqueness. The named projected-mode separation applies to its specific phase family. Restart agreement begins after the support of the correction.

[cofinalVelocityBlowup_of_late_eq](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Contracts.lean#L100) · [localizedPair_exactRealization](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L107) · [localizedPairForce_projectedSeparation](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/LocalizedForceSeparation.lean#L60)

### M9.8 · FDSN_TRANSVERSE_FLAT_RESIDUAL_LIFT

**Hypotheses.** For a pure Euclidean lift in n=3+m, m>0, take a finite-energy R³ seed (u,p,f) and a smooth compact transverse cutoff χ(y) equal to one on a ball. The seed force has the required support and smoothness. The lifted force must meet the same requirements through T*.

The constant extension fails L². The cutoff trial U=(χu,0), P=χp is solenoidal, has energy ‖χ‖₂²‖u‖₂², and retains the original singular core at y=0. Its exact force has horizontal component χf+(χ²−χ)B(u,u)−ν(Δᵧχ)u and vertical component p∇ᵧχ. Thus localization repairs energy and leaves three explicit collar terms to control. A sufficient conditional repair is a finite-energy solenoidal correction vanishing on the core and a pressure correction whose full residual difference cancels these collar terms modulo a force extending smoothly in the admissible class.

**Remaining work.** TFRLₙ stays open. No cited declaration constructs the compensating correction, proves smooth continuation of the collar force at T*, or excludes every competitor on pure ℝⁿ. The periodic expansion supplies the algebraic pattern only.

[theorem_1_1_with_dissipation](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/NavierStokesAndEuler/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/R3/Theorem.lean#L66) · [residualForce](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L24)

### M10.1 · FORCED_CRITICAL_DIRECTIONAL_ENERGY

**Hypotheses.** On a smooth forced trajectory fix the homogeneous critical pivot H=Ḣˢ, V=Ḣˢ⁺¹, V′=Ḣˢ⁻¹, s=d/2−1, ν>0. Calibrate ⟨Au,u⟩=‖u‖²_V, the nonlinear pairing and pressure removal.

Write Y=‖u‖²_H, Z=‖u‖²_V. For u≠0 set e=u/√Y and λ=2 Re⟨−νAe−B(u,e)−B(e,u),e⟩. Bilinearity gives λY=−2νZ−4 Re⟨B(u,u),u⟩. Testing the forced equation against u therefore gives 2Y′+2νZ−4 Re⟨f,u⟩=λY. With ρ=max(λ,0), duality and Young give Y′+(ν/2)Z≤ρY/2+2‖f‖²_V′/ν. Put λ=0 when u=0.

**Remaining work.** The imported critical balance is a periodic finite Galerkin identity, and the norm derivative is modal. Pass to the forced continuum equation in the stated pivot, including its low frequencies and zero-state convention.

[GalerkinSolution.criticalEnergy_balance](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/SingularClosure/CriticalEnergy.lean#L78) · [complex_normSq_hasDerivAt](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ModalEnergy.lean#L20)

### M10.2 · FORCED_INTRINSIC_ACTION_CONTINUATION

**Hypotheses.** M10.1 holds up to finite T. ∫ₛᵀρ<∞ and f∈L²(s,T;V′). For continuation assume a native forced local theory at the same regularity with forcing extending beyond T and compatible low-frequency control.

Multiply the energy inequality by exp(−½∫ₛᵗρ). Its positive lower bound yields sup Y+∫Z<∞. Fourier Cauchy–Schwarz gives ‖u‖⁴_Ḣˢ⁺½≤YZ, hence finite critical L⁴ action. The critical product bound puts B(u,u) in L²V′. Stokes trace and restart in the matched forced theory extend the trajectory. Contraposition forces ∫ρ=∞ at a genuine finite singular endpoint under these hypotheses.

**Remaining work.** The imported interpolation is finite Fourier, and the Serrin-time lemma has a three-dimensional periodic regular-solution hypothesis. Realize the continuum product, terminal trace and forced restart in each claimed domain.

[criticalEnergy_interpolation](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/SingularClosure/CriticalFourierInterpolation.lean#L87) · [CriticalRegularSolution.serrin_time_memLp](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/SingularClosure/CriticalSerrinTime.lean#L90)

### M10.3 · FORCED_UNIT_COMPENSATION_IDENTITY

**Hypotheses.** ρ=λ₊ is locally integrable on [s,T), σ=(−λ)₊. The weighted velocity identity uses the exact M10.1 balance and absolutely continuous scalar energy.

A(t)=∫ₛᵗρ is absolutely continuous on compact subintervals. Thus q=exp(−A) satisfies q(s)=1 and q′=−ρq a.e., giving q(t)+∫ₛᵗqρ=1. For v=q^(1/4)u differentiate ‖v‖²_H=q^(1/2)Y. The product rule replaces λ−ρ by −σ, giving (‖v‖²_H)′+ν‖v‖²_V+(σ/2)‖v‖²_H=2q^(1/4) Re⟨f,v⟩.

**Remaining work.** The primitive lemma treats individual Sobolev Fourier coordinates and the comparison lemma a constant scalar rate. Instantiate the a.e. chain and product rules for the measurable native rate, including possible zeros of u.

[criticalTracePrimitive_ae_hasDerivAt](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor/SingularClosure/CriticalTracePrimitive.lean#L68) · [scalarDecay_of_deriv_le](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M06/ScalarDecay.lean#L17)

### M10.4 · FORCED_TERMINAL_TRACE_ONE

**Hypotheses.** M10.3. H is separable, u is strongly measurable, e=u/‖u‖ on u≠0 and P_u=e⊗e* there, with ρ=P_u=0 on {u=0}.

The map e↦e⊗e* is trace-norm continuous on the unit sphere: its difference has trace norm ≤2‖e−e′‖. Hence qρP_u is strongly measurable with trace norm qρ, whose integral is ≤1. Its Bochner integral over each Borel set defines a positive countably additive trace-class measure Π. Continuity of trace gives Tr Π([s,t])=∫ₛᵗqρ=1−q(t). Taking t↑T gives terminal trace one exactly when ∫ₛᵀρ=∞.

**Remaining work.** The imported scalar transform has zeroth moment equal to mass on the unit interval. The native rank-one trace-class construction, trace interchange and extension to the terminal half-open interval need their own formal adapter. Identifying a singular trajectory also requires M10.2.

[transform_zero](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/MeasureResolvent.lean#L37)

### M10.5 · FORCED_FDSN_TERMINAL_HERGLOTZ_INVARIANCE

**Hypotheses.** A seed and its prefix perturbation have identical velocity and force on [s,T), where 0≤s<T<∞. Use the same ν, native operator J, clock origin s and complexification of H.

Equality on the tail gives equal λ,ρ,q and P, hence equal Π_s and all its moments. For Im ζ>0 the imaginary part of (t−ζ)⁻¹ is (Im ζ)/|t−ζ|²>0, giving a positive-semidefinite imaginary part after integration. If ∫ₛᵀρ=∞ then Tr Π_s((b,T))=q(b)>0 for every s<b<T. Thus the scalar trace measure has support supremum T and (∫tᵐ dTr Π_s)^(1/m)→T, by sandwiching between b·q(b)^(1/m) and T.

**Remaining work.** The periodic localized pair supplies exact tail equality. The scalar HVR resolvent uses a different kernel with nonpositive imaginary part. Construct the time-domain operator integral directly and specialize the moment result to the common terminal measure.

[localizedPairVelocity_eq_seed_off_support](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/LocalizedPair.lean#L101) · [localizedPairForceCorrection_tsupport_subset](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/LocalizedResidual.lean#L54) · [resolvent_im_nonpos](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/MeasureResolvent.lean#L88)

### M10.6 · FORCED_CLOSED_CRITICAL_ADMISSION_BUDGET

**Hypotheses.** An actual forced Stokes reference U and modified correction w exist on [0,T]. Use cutoff θ=1 on [0,r²], r>0, κ=ν−K supₓ√x θ(x)>0 for x≥0, the native trilinear bounds and integrable budget terms.

Testing the modified equation yields y′+κ‖w‖²_V≤β_U y+2‖B(U,U)‖²_V′/κ for y=‖w‖²_H and β_U=2K²‖U‖²_V/κ. Set Θ(t)=∫ₜᵀβ_U, D(t)=e^Θy+(2/κ)∫ₜᵀ e^Θ‖B(U,U)‖²_V′. Differentiation cancels both positive terms, so D(t)+κ∫₀ᵗe^Θ‖w‖²_V≤D(0). If D(0)≤r² then y≤D(t)≤r², even at equality. Thus θ=1 and the residual (1−θ)B(w,w) vanishes.

**Remaining work.** The imported scalar budget theorems consume the integrated dissipation inequality. Prove it for the actual forced reference and justify existence and continuation of the modified trajectory on every horizon claimed.

[heatBudget_unit_iff](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M02/HeatBudgetAdmission.lean#L16) · [heatBudget_forwardInvariant](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M02/HeatBudgetAdmission.lean#L27) · [heatBudget_error_inside](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M02/HeatBudgetAdmission.lean#L53)

## Small-data characterisation

### CH01 · GGH_H12_SIGMA_ZERO_SMALL_INCLUSION

**Hypotheses.** On the unit three-torus let a be real, mean-zero and solenoidal with C_NL‖a‖_Ḣ¹ᐟ²<ν. Use the same global SmallH12 solution U at every finite T. Invoke only the periodic critical instances of M4.1, M4.2 and M4.5.

Write B_D and B_∂ for the two source dissipation and derivative budgets. On nonzero modes A maps Ḣ³ᐟ² to Ḣ⁻¹ᐟ² isometrically, so ‖U‖²_X_T≤‖a‖²+ν⁻¹(√B_∂+ν√B_D)². With the projected equation and trace this yields F(U)=heat(a). Inverse stability and density give a smooth center v with β_v‖U−v‖<1/8. The quadratic remainder therefore gives strict chart admission. Choosing ξ=a−tr(v) makes readout exactly a. Restricting this same U to each T proves the conditional inclusion into ⋂_{T>0}G_{ν,T} at the original smallness radius.

**Remaining work.** Identify the source coefficients, strong trace, weak derivative and projected equation with this precise periodic graph. Realize the two-sided inverse and dense smooth centers at that graph. A rough initial a belongs to the critical readout class. Smoothness is asserted only at positive times.

[NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL.lean#L18) · [GGH_REFERENCE_APPROXIMATION_OF_INVERSE_DENSITY](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L372) · [GGH_REGULAR_REPRESENTATION_APPROX](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M07/RegularRepresentation.lean#L87)

## Optional threshold link

### M11.1 · PC_FINITE_FK_UNIT_ROOT

**Hypotheses.** On a finite wired FK box of radius R≥1 the edge-probability observable θ_R=C_R/Z_R is continuous on [0,1], with endpoints 0,1 and positive partition Z_R. For uniqueness add strict increase.

Set n=R−1 to match the imported rootLevel n=1/(n+2). The intermediate value theorem supplies p_R∈(0,1) with θ_R(p_R)=1/(R+1). Since Z_R>0, (R+1)C_R=Z_R. The explicit imported spin identity for integer q>1 is (R+1)q Z_center=(R+q)Z. Rearranging gives (R+1)(q Z_center−Z)/(q−1)=Z. A wired spin/FK coupling identifying the left numerator divided by q−1 with C_R connects the two formulas in matching normalization.

**Remaining work.** Identify the physical FK connectivity and partition ratios with the imported spin observable at integer q>1. A direct random-cluster adapter must handle q=1 and noninteger q≥1 in the general formulation.

[finiteRoot_exists](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/ISING_CRITICALITY/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean#L105) · [wiredMagnetization_root_iff](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/ISING_CRITICALITY/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/FinitePartition.lean#L248)

### M11.2 · PC_SHARPNESS_LIMIT

**Hypotheses.** M11.1, monotonic finite-box observables in p and physical interior threshold 0<p_c<1. For each fixed p₋<p_c assume θ_R(p₋)=o(1/R). For each p₊>p_c assume liminf_R θ_R(p₊)>0.

For every interior bracketing pair p₋<p_c<p₊, eventually θ_R(p₋)<1/(R+1)<θ_R(p₊). Monotonicity then puts every selected finite root between p₋ and p₊. Shrinking both brackets gives p_R→p_c. The pinned canonical theorem uses radius n+1 and the sufficient concrete subcritical bound K/(n+2)².

**Remaining work.** Bind its wiredCriticalPoint (defined via an infinite observable) to the physical FK threshold, and supply the monotonicity and sub/supercritical estimates for the intended d,q.

[finiteRoots_tendsto_pcInf](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/ISING_CRITICALITY/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean#L183) · [canonicalWiredRoots_tendsto](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/ISING_CRITICALITY/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean#L303)

### M11.3 · PC_GGH_STRUCTURAL_UNIT_GATE

**Hypotheses.** Fix separately the positive FK finite-volume sums of M11.1 and either the realized forced mass of M10.4 or the positive-radius closed budget of M10.6.

Normalize the FK ratio as g_FK=(R+1)C_R/Z_R, so its root gives g_FK=1. On a divergent forced-action tail M10.4 gives g_tail=Tr Π=1. In the finite forced budget M10.6 gives g_budget=D/r²≤1 with equality allowed. The two equality certificates can each be mapped to the scalar value 1, while the full closed-budget condition maps to [0,1].

**Remaining work.** Prove each source normalization and package these as separate predicates. The comparison supplies no map between the FK and NSE parameter spaces, and no implication from an FK root to a singular or regular trajectory.

[finiteRoot_exists](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/LeanCutout/ISING_CRITICALITY/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean#L105) · [heatBudget_unit_iff](https://github.com/randogelist/attack-on-stokes/blob/9b6ec709e19b2aa56b9166269a58d09647e65f1d/Spine/M02/HeatBudgetAdmission.lean#L16)
