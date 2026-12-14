# GGH → MMSM | Mathematical preparation notes (V4)

**Status:** comment-only mathematical planning. These are conditional paper deductions from explicitly stated native and measure-theoretic interfaces. The missing providers remain open; no B-Tier closure, native compilation, or proof certification is asserted. The original GGH root and all 1,000 acceptance objectives remain unchanged.

## 0. Exact measured target and three separate objects

Fix a dimension/domain pair i=(d,Ω), with finite d≥2 and Ω=T^d or R^d. The registered measured carrier D_i is the real smooth solenoidal mean-zero torus space or the real solenoidal Schwartz initial-data space on R^d, as specified in B-Tier.txt. Use its declared measurable structure, and a centered full-support Gaussian probability μ_i fixed before ν>0, h=m+1, the certificate budget and any cutoff. If an exact sampler has been prescribed, use it, not a convenient new sampler.

At fixed i,ν, write τ(a) for the actual maximal physical strong lifetime. Under native local existence, uniqueness, continuation at the terminal trace, and graph soundness/completeness, D_h={a∈D_i:τ(a)>h} is exactly the finite-window native admission set. Let R∞=∩_m D_{m+1}; native restriction and uniqueness identify this with ordinary global regularity. Let A∞ denote the trace image of the **specified selected global** GGH witness family. It must not be redefined merely to ensure that it has full mass.

MMSM asks, separately for every i,ν,

    MeasurableSet A∞,    A∞ ⊆ R∞,    μ_i(A∞)=1.

The original GGH demands exact native graph hits for every safe Sobolev datum and finite horizon. It is not replaced by this measured theorem. For an independently proved GGH root, restricting to D_i gives physical full mass, and actual selected realization is still needed. Conversely, MMSM allows nonempty null physical or selected exceptions. It cannot prove universal GGH by itself.

## 1. A direct candidate for a fixed smooth Gaussian law (MM02–MM04)

For this candidate construction, assume D_i is realized as a complete separable real Fréchet space with countably many increasing defining seminorms p_k. The two measured data carriers are closed linear subspaces of their usual smooth or Schwartz spaces (divergence and periodic mean are continuous). Their required topological and native instances must be supplied, including separability in the actual measured topology. This is stronger than density in a single H^s norm.

Choose a dense sequence v_j, j≥1. Put

    c_j = 2^{-j} / (1 + max_{1≤k≤j} p_k(v_j)),
    X(ω)=Σ_{j≥1} c_j Z_j(ω) v_j,

with independent standard real Gaussian Z_j. For fixed k,

    Σ_{j≥1} c_j p_k(v_j) < ∞

because the finitely many j<k are finite and the tail is bounded by Σ2^{-j}. Tonelli yields E[Σ |Z_j|c_j p_k(v_j)]<∞. Intersect the countably many probability-one summability events. Completeness gives convergence in the actual Fréchet topology almost surely. Define X=0 outside the measurable convergence event; the limit is measurable by the metrizable-space limit theorem.

For each continuous real linear functional ℓ, |ℓ(v)|≤C p_k(v) for some k,C. Hence Σ c_j² ℓ(v_j)²<∞. Finite sums are centered normal and converge in L² as well as almost surely after scalar evaluation. Their characteristic functions converge to that of a centered normal with this variance. Thus the pushforward μ_i is a Gaussian probability (in the locally convex sense).

Full support: take any nonempty neighborhood of a, containing a seminorm ball p_k(x-a)<r. By density of the span of v_j, choose a finite head combination within r/3 of a. Enlarge the head length N until E[p_k(tail after N)]<r/6, extending the desired head coefficients by zeros. The event that the Gaussian head lies within r/3 of that combination has positive probability: it contains an open box in a finite independent normal vector. The tail has p_k<r/3 with positive probability by Markov; it is independent of the head. Their intersection has positive probability and lies in the prescribed neighborhood. This works even if the v_j are not linearly independent. The resulting law has full support.

This construction is a candidate when the project permits choosing the law; it is not an identification with an already frozen sampler. All parameters c_j are determined by i and the chosen data topology, independently of ν,h and budget. A fixed-law estimate for a historical torus sampler does not automatically transfer to this candidate. In particular deterministic viscosity rescaling transports the datum a to a/ν; it does not preserve the given Gaussian law, and scalar-rescaled infinite-dimensional Gaussian laws can be mutually singular. Prove coverage for every ν under the original μ_i or supply a valid measure transport.

## 2. Certificate-time recurrence in probability (MM11–MM15)

Fix i,ν,h,s and the actual normalized native Stokes graph. Assume V3 N0–N2: the graph is quadratic, its derivative has a bounded inverse uniformly on every bounded graph layer, the midpoint identity holds, the canonical global normal flow is constructed for every datum, the residual dissipation and half-speed bounds hold, and exact hits are physically sound. In addition require measurable dependence a↦U_a(n) for each natural certificate time n, using finite-time parameter dependence of the locally Lipschitz ODE; no uniform-in-a or all-time Lipschitz constant is necessary.

Define C_n(a)=||U_a(n)||_X. The new sufficient probability estimate is

    (CERT-PT)  ∀ ε>0 ∃ M<∞ ∃ᶠ n→∞ : μ_i{C_n>M}<ε.

This is open. It is the same quantifier pattern as the existing PrefixTightness contract, but its observable is a **certificate-time graph norm**, not the physical Galerkin budget in the canonical MMSM action route.

Let E={a:liminf_n C_n(a)=∞}. This is measurable; for every M, its indicator is bounded by liminf_n 1_{C_n>M}. Fatou gives

    μ_i(E) ≤ liminf_n μ_i{C_n>M}.

CERT-PT gives μ_i(E)≤ε for all ε, hence μ_i(E)=0. Thus almost every datum has a bounded cofinal sequence of certificate visits. V3 N2 gives an exact hit from repeated bounded-layer coercivity, residual dissipation and midpoint Cauchy convergence. Consequently

    CERT-PT ⇒ μ_i(D_h)=1

under the named native hypotheses. The all-data GGH provider GGH-0848 is **not** discharged by this statement.

There is a conditional converse for the recurrence event, not for physical regularity in general. With the full V3 N2 local trapping argument, a recurrent orbit is bounded on its entire future and on its compact initial certificate interval. Hence if recurrence holds a.s., K(a)=sup_n C_n(a) is finite a.s. and measurable, so μ_i{K>M}→0. This gives CERT-PT even uniformly in n. Also if K=∞, recurrence would contradict local trapping, so C_n→∞ on that event. This justifies using the inspected generic `infiniteBudget_null_of_prefixTightness` with C_n and K after establishing these hypotheses. There is no claim that existence of some native graph hit implies recurrence of the chosen canonical orbit. In particular CERT-PT is a sufficient MMSM donor, not an asserted equivalence with ordinary regularity.

For the V3 N4 forced weighted numerator, let q_n=⟨U_a(n),W U_a(n)⟩/||U_a(n)||² for nonzero U, with zero trajectories treated separately (set q_n=0 there only for this measurable limsup test). If the uniform-in-certificate-time upper numerator bound C_W(i,a) is available per datum, then limsup q_n>0 implies recurrence. A sufficient open lower-tail estimate, on nonzero data, is

    ∀ ε>0 ∃ δ>0 ∃ᶠ n : μ_i{a≠0:q_n(a)<δ}<ε.

Fatou with {a≠0:limsup q_n=0} proves that event null. No uniform bound on C_W over all a is required for the pointwise implication. At a=0, the zero-seed stationary orbit is handled directly. Positivity or bounded numerator alone gives no such lower-tail estimate.

## 3. Conull radial Osgood route (MM16)

Keep the original AB63/AB64 observable and native hypotheses, or use a separately calibrated safe variant. In particular D_h is open, it contains a small-data neighborhood of zero, the solution chart is C¹ on D_h, bounded-layer continuation holds, and the positive normalized q detects escape near a nonzero radial endpoint. Define the nonnegative signed flux

    F(a)=[-Dq_W(a)[a]]_+/φ(q_W(a))

on nonzero admitted data only, with the original divergent Osgood primitive. φ is Borel and strictly positive on (0,1], bounded below on positive compact subintervals; no global continuity across its breakpoints is needed.

For λ_j=2^{-j}, choose the measurable band B_j of data with λ_j a in the small-data neighborhood (handle zero separately). The bands cover D_i. For a∈B_j and λ∈[λ_j,1], let I_j(a,λ)=1 if every point of the radial segment [λ_j,λ]a lies in D_h, and 0 otherwise. In the native topology, the segment condition is open relative to (a,λ) because the continuous map (a,λ,t)↦((1-t)λ_j+tλ)a maps the compact t∈[0,1] into the open D_h; use the tube lemma. Thus the first-component predicate is Borel. Define f_j(a,λ)=F(λa) when a≠0 and I_j=1, and 0 otherwise. The positive denominator and differentiable chart give the required Borel flux on its actual domain. Prove these statements for the chosen topology rather than assuming global differentiability outside admission.

The following sufficient estimate is open:

    ∫_{B_j} ∫_{λ_j}^1 f_j(a,λ) dλ/λ dμ_i(a) < ∞    for every j.

Tonelli gives a.s. finiteness of the path integral on B_j. If a has a first finite endpoint in [λ_j,1], the stopped integral includes the full improper integral before that endpoint (it is not made finite by assigning zero after the endpoint). The AB64 scalar estimate bounds Θ(q) there, and the independent numerator bound and bounded-layer continuation admit the endpoint. Openness contradicts a first exit, including failure at λ=1. Hence almost every target in B_j is admitted. Take a countable union of the bands after removing the countable union of null exceptions. This yields μ_i D_h=1. An independent a.s. finite path-integral proof would also suffice without the finite expectation bound.

The outer probability remains the fixed law of the unscaled target a. No invariance or absolute continuity of the law of λa is assumed. The estimate does not supply a locally bounded ambient K or the all-data AB63 condition. It is a distinct, weaker-in-scope sufficient probability provider and must not be counted as its closure.

## 4. Window mass, action mass, and the two-defect junction (MM17–MM34)

For selected native windows W_m with shortening preserving exact trace, let A_m be their admitted images and S_{m,k} increasing measurable finite-cost sections exhausting A_m. If the windows shorten within the **selected** model, A_m is antitone. Finite probability continuity and measurability give

    μ_i(∩_m A_m)=inf_m μ_i(A_m)=inf_m sup_k μ_i(S_{m,k}).

For this route it suffices to prove every inner sup is 1 and μ_i((∩_m A_m)\A∞)=0 (or exact global selected realization). Neither a large finite-section mass nor the existence of a smooth trajectory on every horizon proves the second condition. No interchange of inf and sup is allowed.

For physical QE, the actual improper finite-horizon action of the ordinary maximal solution is to be calibrated with strict survival: finite A_m(a) iff τ(a)>m+1. If this equivalence is supplied then Q=∩_m{A_m<∞}=R∞. For a cutoff route, instead use the actual B_{m,n} and C_{m,n}, K_m=sup_n B_{m,n}, failure inclusion R∞ᶜ⊆∪_m{K_m=∞}, C≤K, and K=∞⇒C_n→∞. Native fixed-law prefix tightness or the capped-burst sufficient condition yields null infinite-budget events. The physical action is not the graph norm of the off-shell certificate flow. Proofs for the registered T3 projected QFB horizon do not automatically apply to R^3 or higher dimensions.

A capped-burst sufficient estimate is also open. Given a high-mass band E, x>0, finite M, and a measurable nonnegative W_n with C_n≤M on E∩{W_n<x}, assume μ_i(Eᶜ)≤ε and arbitrarily late n have ∫min(W_n,x)≤εx. Since x1_{W_n≥x}≤min(W_n,x), the tail of C_n is bounded by 2ε. Choosing ε as one third of the target tolerance gives strict cofinal tightness. This is a receiver; existence of the cap and the bound is not established by the elementary inequality.

With measurable A∞⊆R∞ and R∞ measurable, the disjoint partition of D_i gives the exact real-valued defect identity

    1 = μ_i(A∞) + δ + g,
    δ=μ_i(R∞ᶜ),    g=μ_i(R∞\A∞).

Each term is nonnegative. Thus full selected mass iff δ=g=0 under the stated measurability and soundness. With Q=R∞, this is the exact MMSM/QUANTUM_EXCLUSION junction. It preserves both independent gaps, except when the fixed selected model has been independently proved exhaustive on regular data. A null accessible radial frontier need not imply either δ=0 or g=0.

## 5. Conull mixed-route gluing and direct assembly

For each fixed i,ν, it suffices to construct measurable E_m⊆D_{m+1} with μ_i(E_m)=1. Different proof routes can establish native admission for different data/horizons, provided their union supplies a measurable conull set for every horizon. Then E=∩_m E_m is measurable and conull. At a∈E, the exact strong solutions through all cofinal horizons agree on overlaps by native uniqueness. They glue into an ordinary global strong solution, so μ_i R∞=1. If the chosen global witness family does not realize every such path, an additional conull lift or null gap g is required. Native soundness and measurability of A∞ remain separate inputs. In a deliberate exhaustive-model construction, prove A∞=R∞ from the selected witness definition and exact global realization; never change a frozen model to obtain that equality after the fact.

The inspected `MMSM_of_routes` consumes a fixed μ_i, native spine, measurable admitted event and one CoverageRoute for **every** i,ν. The per-cell route may be window-based, physical-action based, or a full-mass conull GGH construction normalized through full_of_null_gap. No torus/whole-space equivalence is required for direct construction. There is no common probability-one event asserted over uncountably many viscosities. A full deterministic GGH proof would also supply physical coverage of the measured core, but is not a necessary predecessor of MMSM. Both original mathematical targets remain open.

## 6. Negative controls and remaining proof duties

- A finite-dimensional accessible frontier can have measure zero while the nonadmitted remainder has positive measure. Do not equate these events.
- Full support means nonempty open sets have positive mass, not that every nonempty closed or exceptional set does.
- Cofinal tightness must have threshold M fixed before cutoff n (for each tolerance). A threshold M_n growing with n does not prove it.
- Do not use global or selected existence as a hidden input to derive its own coverage estimate. All conull receiver arguments require native calibration first.
- The 36 MM contracts are overlays on the original GGH milestones, not new milestone IDs. Some are proposed definitions or conditional identities; others are genuinely open estimates. The actual count of remaining WX cannot be inferred from this planning ledger.
- No Lean, Lake, local kernel audit, hashing, CI polling or submission. No provider pin, repository project goal, or evidence state changed.
