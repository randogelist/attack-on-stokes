# Constructive main entrypoints — additive dependency amendment

**B-Tier architecture and scoped mathematical derivations.** The project goal remains GGH_REGULAR_REPRESENTATION; M1–M6 are the common structural theorem, M7/M8 the existing terminal alternatives. The original 48 construction targets and 23 supporting endpoints remain unchanged. Eight new constructive edges CE01–CE08 are counted separately (four mathematically derived, four open/partially open). They do not replace the canonical M/AB/R/E numbering.

Base: `0ae806fcc148674a0d9d2d6a9a6bb5524e5ed685`. Provider observed: `b98c3977bab14e9e0eaaa5de3a8a1bb664fcf555` (not adopted). Active native batch WR05C unchanged.

## 1. User-designated constructive inputs

<a id="priority-theorems"></a>

### Priority-Base

| ID | Priority | Native declaration | Packet selector |
|---|---|---|---|
| C1 | NSE_A ↔ NSE_B | [`MethbokeAddon.NSEABReduction.equivalence_iff_obstruction_transfer`](../LeanCutout/Library/NSEABReduction/file_0000000039f88210bb5e4ca0cb74beba-v1/NSEABReduction.lean#L98) | [H0108](../LeanCutout/CompilePackets/Historical/HP01/DumpEndpoints/H0108/Check.lean) |
| C2 | $C^\infty_{\sigma,0}$ representation | [`Emperor.ANALYTICAL_EMPORER_IDENTITY`](../LeanCutout/Library/Modified-NSE-4330-v2/file_000000005dd881f4a0f1e42ed9fb77e0-v1/src/AnalyticalEmporerIdentity.lean#L22) | [PR01](../LeanCutout/CompilePackets/PlannedRoots/endpoints/PR01/Check.lean) |
| C3 | QFB | [`QuasiFeffermanB.QUASI_FEFFERMAN_B_COMPOSED`](../LeanCutout/Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/Root.lean#L15) | [PO07](../LeanCutout/CompilePackets/ProjectOwners/endpoints/PO07/Check.lean) |
| C4 | $\dot H^{1/2}_{\sigma,0}$ small-data initialisation | [`SingularClosure.NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL`](../LeanCutout/Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL.lean#L18) | [PR06](../LeanCutout/CompilePackets/PlannedRoots/endpoints/PR06/Check.lean) |

**C1 reduces domain transfer to two obstruction transfers.** At each fixed $\nu>0$, $A_\nu$ concerns global smooth unforced solvability on $\mathbb R^3$ and $B_\nu$ the corresponding periodic problem on $\mathbb T^3$. The native declaration gives

$$
(A_\nu \leftrightarrow B_\nu) \quad\Longleftrightarrow\quad
(\mathrm{Obstruction}_{\mathbb R^3}(\nu) \leftrightarrow \mathrm{Obstruction}_{\mathbb T^3}(\nu)).
$$

Both directions on the right remain open (CE01 and CE02).

**C2 gives coordinates for the initial datum.** On the unit three-torus, the arithmetic Fourier map is a continuous real-linear equivalence from $C^\infty_{\sigma,0}(\mathbb T^3)$ to the admissible prime-indexed coefficient space. Fourier synthesis recovers the original field pointwise, and every admissible family determines a unique smooth field. Passing from this data representation to GGH admission requires a separate certificate.

**C3 supplies the smooth tail.** For $\nu>0$ and periodic, solenoidal, mean-zero $L^2$ data $a$, QFB supplies Leray–Hopf existence. Every such solution has a smooth representative on the tail from $T_Q=2\tau_Q$, where $\tau_Q=\lVert a\rVert_2^4/(8\pi^2\nu^5)$. At every restart time $\delta>\tau_Q$, the tail satisfies energy equality and uniqueness from the restart trace. Globalization from time zero still requires a regular prefix that agrees with this tail. [QFB contract](../LeanCutout/Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean#L52) · [Cutoff definitions](../LeanCutout/Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean#L42)

**C4 initialises the same solution in Fourier and physical space.** On the unit three-torus, assume `CriticalSigmaZero a`, positive viscosity and the strict native bound `criticalNonlinearConstant * ‖a‖ < ν`. The regular solution is continuous in the critical norm down to time zero, where its state equals $a$. Its Leray–Hopf velocity has the prescribed physical initial value almost everywhere, recovers the Fourier coefficients of $a$ and converges strongly to that value in $L^2$ from the right. The same solution is Leray–Hopf unique and smooth for positive time. [Lean initialisation](../PriorityBase/H12Small/PriorityBase/H12Small.lean)

The original three selectors were staged at `20283bd`. The QFB root also has an upstream verification record at the selected Methlib revision. [Native declaration coverage](../LeanCutout/BATCH_74_ENDPOINT_COVERAGE.json) · [Historical QFB evidence](BRIDGE_SOURCE_INDEX.md#historical-evidence-anchors)

**AHVRPNT unconditional amendment.** For the conductor-one principal character, A21 supplies continued-prime-power reconstruction and A28 gives convergence of the prime-power-moment statistic against every compactly supported continuous real test function. The native principal witness discharges the character-specific assumption. The all-character headline A01 takes `ArithmeticHilbertVectorResolvent` as a hypothesis. The amendment is an independent arithmetic statement. Its WSL target checks the transitive axiom list. [Lean assembly](../LeanCutout/CompilePackets/AHVRPNT/AHVRPNTChecks/PriorityBase.lean)

[H0108 assembly](../PriorityBase/H0108/PriorityBase/H0108.lean) · [PR01 assembly](../PriorityBase/PR01/PriorityBase/PR01.lean) · [PO07 assembly](../PriorityBase/PO07/PriorityBasePO07.lean)


## 2. Dimensional adapters and existing native bridges

| ID | Target | Status |
| --- | --- | --- |
| D1 | `NSE_AB_DIMENSIONAL_EXTENSION` | Separate proposition-level domain transfer in every d≥2, with actual dimension/domain smooth-data and obstruction contracts. d=2 both sides mathematically covered by M4.3a, conditional on native realization. |
| D2 | `ARITHMETICAL_CINF_SIGMA_DIMENSIONAL` | Prime valuation arithmetic on T^d; independent continuous Fourier realization on R^d using actual weighted norms and constraints. |
| D3 | `QFB_DIMENSIONAL_EXTENSION` | A separately proved tail for each actual domain/dimension, with a matching prefix and overlap; previous d≤4 survival bounds are sufficient prefix-to-tail results, not an all-data QFB theorem. |
| D4 | `CRITICAL_SMALL_DIMENSIONAL_EXTENSION` | s=d/2−1, H^s_sigma finite-energy critical data, mean zero periodic; D_d||a||_{dot H^s}<ν by actual homogeneous energy argument. |

D4 uses the previously derived strict homogeneous energy criterion \(D_d\|a\|_{\dot H^{d/2-1}}<\nu\), not automatic dimensional extrapolation of SmallH12. C4's frozen 3D \(C_{\rm NL}\) remains distinct.

| ID | Native bridge | Existing support |
| --- | --- | --- |
| G1 | `GGH_NATIVE_HILBERT_REALIZATION` | M4.1, M4.2, M4.5, M3.1 |
| G2 | `GGH_ARITHMETICAL_REFERENCE_GENERATION` | AB18, M4.4i |
| G3 | `GGH_CRITICAL_ADMISSION_CERTIFICATE` | R01, R02, M4.3b, M4.4f, M4.4i, M5.2a |
| G4 | `GGH_GLOBALIZATION` | M4.4, M3.2, DU03, AB14, AB15, AB19 |

The common native structure does not require the open C1 or general C3 transfers as hypotheses. They are separate constructive providers. Use exact cofinal horizons if no matching QFB tail is available.

## 3. CE04 — all-dimensional periodic arithmetic

Fix d≥2 and the first d distinct primes p_1,…,p_d. Let

$$
G_d=\left\{\prod_{i=1}^d p_i^{k_i}:k\in\mathbb Z^d\right\},
\qquad \mathfrak e_d(k)=\prod_i p_i^{k_i},
\qquad v(g)=(v_{p_1}(g),\ldots,v_{p_d}(g)).
$$

Unique factorization in the positive rationals gives inverse group isomorphisms, with \(v(gh)=v(g)+v(h)\). This yields an exact reindexing of Fourier coefficients, not a new independent estimate on them.

The admissible arithmetic smooth sequence space consists of \(b:G_d\to\mathbb C^d\) with

$$
b_1=0,\qquad b_{g^{-1}}=\overline{b_g},\qquad
v(g)\cdot b_g=0,\qquad
\sum_{g\in G_d}(1+|v(g)|)^m\|b_g\|<\infty\quad(\forall m\in\mathbb N).
$$

Fourier synthesis and uniqueness identify this with real \(C^\infty_{\sigma,0}(\mathbb T^d)\). For smooth functions the coefficient decay follows by repeated integration by parts and the summability of sufficiently large negative powers on the lattice. Conversely the weighted ℓ¹ assumptions permit termwise differentiation to all orders with uniformly convergent series, giving smoothness and all constraints. These estimates also prove continuity in both directions for the usual smooth/weighted-sequence Fréchet topologies. Parseval transports each Sobolev norm with physical \(\lambda(g)=4\pi^2|v(g)|^2\); homogeneous weights omit g=1. The actual signed projected convection, for smooth trajectories, is reindexed as

$$
\partial_t b_g=-\nu\lambda(g)b_g
-2\pi i P_{v(g)}\sum_{hr=g}(b_h\cdot v(r))b_r,\qquad g\ne1.
$$

The symbol \(P_k=I-k\otimes k/|k|^2\) is the native Leray projection. The mean is zero, using the divergence form. On compact smooth time intervals absolute weighted summability justifies the reindexing. This supplies a dimension-generic mathematical arithmetic model; it does not prove the missing arithmetic bounds for coverage. On R^d, keep continuous Fourier variables and weighted measure; G_d cannot encode all real frequencies bijectively.

## 4. CE06 — countable arithmetic reference dictionary

Fix ν>0, d, domain, and positive rational horizon τ. Construct reference paths by actual linear Stokes coordinates, not by assuming an NSE solution.

* Periodic: take finite symmetric nonzero frequency sets, rational real and imaginary coefficient vectors satisfying transversality and conjugate symmetry, and time-dependent forcing with rational polynomial coefficient vectors obeying the same constraints. Rational vectors are dense in each real rational kernel k·c=0 (the integer-frequency Leray projection has rational entries). All such codes form a countable set. Solve the exact finite-mode forced linear Stokes equation; its solution is a smooth real solenoidal reference. With ν fixed, no rationality of the resulting solution is required.
* Euclidean: take bounded symmetric rational-radius annuli away from zero and rational complex vector step functions on finite unions of rational-coordinate boxes, restricted to the annulus. Apply the bounded transverse projection and the Hermitian reality projection \((c(\xi)+\overline{c(-\xi)})/2\). Both preserve weighted norm bounds, commute with scalar even frequency cuts, and fix the target constrained functions. Take finite sums of such vector functions with rational polynomial time coefficients. The countable set of codes yields bounded-frequency, spatially smooth actual Stokes paths; a band is not finite rank.

For any actual graph reference whose datum and forcing have both inhomogeneous and required homogeneous norms finite, approximate by high/low symmetric frequency truncations, which converge by weighted dominated convergence. On each annulus the two weights are equivalent, and simple-function density and rational polynomial density in scalar finite-interval L² give simultaneous approximation of the forcing. On the torus the same argument uses finite Fourier sums. The inhomogeneous Stokes estimate and homogeneous difference estimate (M4.2b/M4.4i) give convergence in the actual graph, \(C_t\dot H^s\), \(L^2_t\dot H^{s+1}\) and \(L^4_t\dot H^{s+1/2}\), including exact endpoint trace convergence. The continuous homogeneous bilinear product gives convergence of the signed residual in \(L^2_t\dot H^{s-1}\). At d=2 only forcing already known to have the finite negative homogeneous norm is being approximated in that norm; no arbitrary inhomogeneous forcing is presumed to possess it.

The dense dictionary is therefore suitable for the existing finite-prefix defect certificate. It is not a uniformly terminating reference search.

## 5. CE07 — countable ball exhaustion of the finite-action domain

Let \(s=d/2-1,\ \alpha=s+1/2,\ D=D_d>0\) be the matching homogeneous product constant. For a dictionary reference v on a positive rational interval [0,τ], put \(c=v(\tau)\), and let

$$
B_v=\int_0^\tau\|v\|_{\dot H^\alpha}^4dt+
\frac{\|c\|_{\dot H^s}^4}{2\nu},\qquad
R_v^2=\int_0^\tau\|v_t+\nu Av+\mathcal B(v,v)\|_{\dot H^{s-1}}^2dt .
$$

Here \(R_v^2\) denotes a scalar squared residual budget, **not** the response inverse operator (use a different identifier in formal code). From M4.4i the strict sufficient condition is

$$
\frac{16D^2}{\nu^2}
\left(\|a-v(0)\|_{\dot H^s}^2+\frac2\nu R_v^2+
\frac{D^2}{\nu^2}\|c\|_{\dot H^s}^4\right)
e^{216D^4\nu^{-3}B_v}<1.
$$

Define the squared radius

$$
\rho_v^2=\frac{\nu^2}{16D^2}e^{-216D^4\nu^{-3}B_v}
-\frac2\nu R_v^2-\frac{D^2}{\nu^2}\|c\|_{\dot H^s}^4 .
$$

Omit nonpositive values. The finite-energy globally finite-action admission domain is exactly

$$
\boxed{\mathcal G_{\nu,\mathrm{fin}}
=\bigcup_{\tau\in\mathbb Q_{>0},\,v\in\mathcal D_{\tau},\,\rho_v^2>0}
\{a\in H^s_\sigma:\|a-v(0)\|_{\dot H^s}<\sqrt{\rho_v^2}\}.}
$$

For periodic spaces retain zero mean. Sufficiency is M4.4i with the explicit heat tail. Necessity: for a known finite-action solution choose a sufficiently large rational τ where its terminal homogeneous norm is small (M4.4g). Its exact prefix has zero residual and exact datum, and the finite action is uniformly bounded, hence the strict defect inequality eventually holds. Approximate that fixed prefix by CE06 and use strictness plus convergence of all budget terms to obtain a dictionary code. Thus the union is exact, not only a sufficient union of balls. In d≤4 the earlier survival results identify global native regularity with finite action; no such identification is claimed for arbitrary d≥5.

## 6. CE08 — countable finite-horizon cover and global intersection

For an integer N>0, take the same dictionary on [0,N], but omit the heat tail. Set \(B_{v,N}=\int_0^N\|v\|_{\dot H^\alpha}^4dt\) and \(R_{v,N}^2=\int_0^N\|\mathcal R_v\|_{\dot H^{s-1}}^2dt\). Then

$$
\boxed{\rho_{v,N}^2=\frac{\nu^2}{16D^2}
e^{-216D^4\nu^{-3}B_{v,N}}-\frac2\nu R_{v,N}^2.}
$$

The stopped energy proof of M4.4f applies on a finite horizon as well. If the strict ball condition holds, the actual unforced solution starting at a cannot reach the error-layer boundary before N; its homogeneous action remains bounded there. Its L² energy controls Euclidean low frequencies on the finite interval, hence the existing native inhomogeneous continuation excludes an earlier finite maximal time, including N. This yields an actual graph hit through N. Conversely any already admitted exact graph hit has zero defect and a finite action on [0,N], so its strict inequality holds with a positive margin; CE06 approximation gives a dictionary reference with the same strict inequality. Thus

$$
\boxed{D_N=\bigcup_{v\in\mathcal D_N,\,\rho_{v,N}^2>0}
B_{\dot H^s}(v(0),\sqrt{\rho_{v,N}^2})\cap H^s_\sigma.}
$$

The global exact graph admission domain is

$$
\boxed{\mathcal G_\nu=\bigcap_{N=1}^{\infty}D_N}
$$

after native representation soundness/completeness. The solutions at the same datum on all integer horizons agree on overlaps by actual native uniqueness. Their union is one global trajectory. This is a relative G_delta in the homogeneous critical norm on the finite-energy data class. It does not imply the global domain is open in d≥5, and does not impose finite total action. It gives the constructive route when no independently established QFB tail is available.

## 7. New edge register

| Index | Name | State |
| --- | --- | --- |
| CE01 | `NSE_AB_R3_TO_T3_OBSTRUCTION_TRANSFER` | OPEN |
| CE02 | `NSE_AB_T3_TO_R3_OBSTRUCTION_TRANSFER` | OPEN |
| CE03 | `NSE_AB_DIMENSIONAL_TRANSFER_CONTRACTS` | OPEN_EXCEPT_SCOPED_D2_MATHEMATICAL_COVERAGE |
| CE04 | `GGH_PRIME_VALUATION_DIMENSIONAL_REALIZATION` | B_TIER_DERIVED_NOT_FORMALIZED |
| CE05 | `GGH_DIMENSIONAL_QFB_TAIL_SCOPE_ADAPTER` | GENERAL_EXTENSION_OPEN_SCOPED_SURVIVAL_SUPPORT_DERIVED |
| CE06 | `GGH_COUNTABLE_ARITHMETIC_REFERENCE_DICTIONARY` | B_TIER_DERIVED_NOT_FORMALIZED |
| CE07 | `GGH_COUNTABLE_GLOBAL_FINITE_ACTION_CERTIFICATE_EXHAUSTION` | B_TIER_DERIVED_NOT_FORMALIZED |
| CE08 | `GGH_COUNTABLE_FINITE_HORIZON_COVER_GLOBAL_INTERSECTION` | B_TIER_DERIVED_NOT_FORMALIZED |

The remaining universal constructive junction is

$$
\boxed{\forall a\in S\ \forall N\ge1\ \exists v\in\mathcal D_N:
\rho_{v,N}^2>0,\quad\|a-v(0)\|_{\dot H^s}^2<\rho_{v,N}^2.}
$$

This is an equivalent certificate formulation of the existing universal coverage target, conditional on native adapters. It is **open**, not a new independent conjecture or a completed arithmetic reference generator. CE07 provides a sufficient stronger global finite-action route in general dimension. C1/D1 and C3/D3 are independent transfer/tail provider problems, not mandatory prerequisites of CE08 or the common representation theorem.

## 8. Count and verification boundary

Four principal source inputs, four dimensional adapter nodes, four GGH construction nodes. Eight additive constructive edges, with four derived mathematically (CE04, CE06–08), four open or partially open (CE01–03, CE05). Keep 48 canonical targets (45 required, 3 optional) and 23 previous supporting endpoints; 56 is the separately tracked canonical-plus-new-constructive edge count, not a replacement of the original 48 or a count of verified declarations. The universal certificate existence question is the existing coverage problem, not an extra counted edge.

No Lean execution, hash calculation, evidence promotion, provider pin adoption or production certification. C1 and C2 have native source selectors H0108 and PR01. Their mathematical transfer and admission obligations are recorded above. Native Fourier/Bochner/PDE calibration remains required; no proof of general dimensional NSE_A↔NSE_B or QFB, no proof of universal coverage, no assertion of an actual obstruction. The project goal and native batch WR05C are unchanged.

[Machine-readable constructive register](CONSTRUCTIVE_ENTRYPOINTS.json) · [Global defect certificate](GLOBAL_DEFECT_ADMISSION_B_TIER.md) · [Original frontier](MAIN_FRONTIER.json)
