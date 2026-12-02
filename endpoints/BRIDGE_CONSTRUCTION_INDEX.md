# Bridge construction index

Nine indexing rounds. The 47 public subbridges remain exactly the entries of [MAIN_FRONTIER.json](MAIN_FRONTIER.json). This document is a proposed work order, not a new theorem or evidence promotion.

[B-Tier derivations from pinned imports](BRIDGE_IMPORT_DERIVATIONS.md) cover all 47 bridge rows and CH01, with hypotheses, declaration links and remaining native obligations.

## Indexing rounds

| Round | Result |
| --- | --- |
| 1 | Six historical source-evidence anchors; exact tested commits and conditional scopes. |
| 2 | 36 source headers for native Fourier, Duhamel, Leray and continuation interfaces. |
| 3 | 11 additional source headers for the independent finite-section nullity route; all 47 bridge planning rows; six WR05C preparation slots. |

## Active native batch: WR05C

The Stokes coordinate map must be an actual onto linear isometry from a native trajectory space to the scaled initial/forcing Hilbert sum. A completion alone cannot supply an initial trace or actual weak PDE. Nonlinear Duhamel response remains M4.2, not a premise of this linear batch.

| Planning slot (not a public bridge) | Construction | Completion condition |
| --- | --- | --- |
| WR05C-L1 | Define weighted solenoidal datum/forcing coordinate spaces with complete Hilbert instances, torus mean-zero and Rn real conjugate symmetry, and fixed Fourier normalization. | Actual real closed subspaces; no bare unconstrained coefficient space. |
| WR05C-L2 | Construct scalar integrating-factor primitive P(t) for smooth modal forcing; use compiled forced-mode constructor and energy inequality. | P(0)=0 and exact scalar ODE/initial trace on the horizon. |
| WR05C-L3 | Prove smooth finite-mode estimates independent of number of modes, including the time derivative and inhomogeneous low frequencies. | Uniform graph estimate for differences; distinguish supplied smooth primitives from arbitrary L² forcing. |
| WR05C-L4 | Extend to arbitrary data and L²_t H^(s−1)_x forcing by Cauchy completion, establishing weak derivative and L²_t H^(s+1)_x output. | Native solution exists for every coordinate pair and preserves the exact PDE residual. |
| WR05C-L5 | Establish C_t H^s trace, initial datum, uniqueness and linearity; identify the genuine trajectory space with the full initial/forcing Hilbert sum. | Onto linear isometry with scaled forcing norm; inverse is actual Stokes solution, not a definition disconnected from PDE. |
| WR05C-L6 | Construct dense smooth initial/forcing/reference paths in the exact graph norm; no NSE-solution condition on smooth references. | Supports M4.5; defer nonlinear Duhamel fields until M4.2. |

## Independent abstract measure route

M6.4–M6.6 can be prepared under explicit openness of a finite-section set, without settling AB63 or the native NSE admission question. Native instantiation still needs M4.3.

1. On each fixed ray the preimage of U under tau ↦ exp(tau) e is open in R. Its interval components are pairwise disjoint; choose a rational anchor in each, with at most two finite endpoints per component. Treat unbounded intervals explicitly. Countable finite endpoints give null radial sections.
2. For each rational anchor, restrict to its open direction subdomain. Compact subintervals of the radial component persist locally by openness and compactness, yielding lower semicontinuity of the right endpoint and upper semicontinuity of the left endpoint (extended-real values). Restrict to finite endpoints and prove Borel graphs. Countable union gives a Borel accessible endpoint relation.
3. For dimension d>=1 identify V with R^d using orthonormal coordinates. Cover nonzero x by signed charts x_i ≠ 0: write x=r( e_i + sum_{j≠i} y_j e_j ) with r=x_i ≠ 0. For fixed y and fixed sign of r, countability of log-amplitude endpoints implies countable r-sections after the change of radial coordinate. Pull back the Borel endpoint relation to (y,r). Fubini/product-nullity gives nullity in coordinates.
4. Restrict the polynomial chart map (y,r) ↦ r(e_i+sum y_j e_j) to countably many bounded boxes. Establish LipschitzOnWith on each such box; use hausdorffMeasure_pi_real and the Lipschitz image bound in dimension d, plus finite-product measure coordinate identification, to obtain nullity of each image. Countably union charts and include the singleton origin (null for d>=1). Handle d=1 separately or by the zero-coordinate product.
5. Transport the result back to V by the orthonormal measure equivalence. This is an alternative derivation of the same polar-null statement, not an assertion that the entire boundary or exceptional set has measure zero.

Exact remaining interfaces: Exact semicontinuity/Borel graph formalization, including anchor subdomains and extended-real endpoints. Exact finite-coordinate product measure identification, chart continuity and bounded-box Lipschitz proof, and the d=1 case. Native openness and instantiation are separate from the abstract result.

## Proposed proof scheduling

The following are proposed prerequisites for the selected route. They are not a revision of the canonical Main tree or proof of a minimal dependency graph. Conditional abstract portions may be built before eventual native instantiation.

| Bridge | Planning prerequisites | Lane | Remaining work |
| --- | --- | --- | --- |
| M4.1 | Independent core / external adapter | NATIVE_FOUNDATION | Construct actual finite-horizon Stokes coordinates and onto isometry, not merely an abstract Hilbert completion. |
| M4.2 | M4.1 | NATIVE_FOUNDATION | Calibrate the symmetric Duhamel operator, critical product estimate, finite causal cuts, and bounded inverse. |
| M4.3 | M4.2, M4.5 | NATIVE_FOUNDATION | Small-data ball, openness, bounded-layer continuation and exact native strong readout; no universal bound. |
| M4.4 | M4.3 | NATIVE_ADAPTER | Finite-horizon restriction/uniqueness and gluing, or separately matched 3D periodic QFB overlap. |
| M4.5 | M4.1 | NATIVE_FOUNDATION | Density of actual smooth solenoidal data and reference paths via the Stokes-coordinate isometry. |
| M3.1 | M4.2, M4.3, M4.5 | NATIVE_ADAPTER | Identify the exact abstract graph hit with a strong ordinary NSE solution at the same trace. |
| M3.2 | M3.1, M4.4 | NATIVE_ADAPTER | Coherent horizons or an independently certified tail at that exact datum. |
| M1.1 | M3.1, M4.5 | QUOTIENT_ASSEMBLY | Restrict witnesses to native smooth readouts. |
| M1.2 | M1.1 | QUOTIENT_ASSEMBLY | Prove quotient bijection in this bridge using L_REP, then compose its inverse with the total seed retraction. No M2 premise required. |
| M2.1 | M1.2, M3.1 | QUOTIENT_ASSEMBLY | Expose the reverse quotient readout and image equality; do not identify the raw witness readout with a bijection. |
| M2.2 | M2.1 | QUOTIENT_ASSEMBLY | Composition equals the specified retraction, with exact admitted-data fidelity. |
| M2.3 | M2.2 | QUOTIENT_ASSEMBLY | Admitted restriction is bijective; ambient injectivity remains equivalent to universal coverage. |
| M5.1 | Independent core / external adapter | INDEPENDENT_CORE_CANDIDATE | Smooth solenoidal Lie algebra and projective-limit topology; independent of global NSE admission. Exact native core compatibility still required. |
| M5.2 | M4.2, M4.3, M2.1, M5.1 | NATIVE_ADAPTER | Construct safe-Sobolev solution charts, differentiability, and tangent trace inverse. |
| M5.3 | M5.1, M5.2 | QUOTIENT_ASSEMBLY | Transport the smooth bracket and weak metric through the actual tangent isomorphism. |
| M6.1 | M4.1, M4.5 | DENSITY_ASSEMBLY | Dense smooth reference core in X_T and separate dense heat core in E(H_c). |
| M6.2 | M4.5, M5.2 | DENSITY_ASSEMBLY | Bounded-below tangent lift using trace and completeness, then relative density. |
| M6.3 | M4.3, M4.5, M3.1 | DENSITY_ASSEMBLY | Relative admitted-domain density via openness and continuous solution map. |
| M6.4 | Independent core / external adapter | INDEPENDENT_ABSTRACT_CANDIDATE | For an explicitly open radial section, enumerate components by rational anchors. Native instantiation later uses M4.3. |
| M6.5 | M6.4 | INDEPENDENT_ABSTRACT_CANDIDATE | Prove Borel endpoint graphs on each open anchor domain via upper/lower semicontinuity and finite-endpoint restriction. |
| M6.6 | M6.5 | INDEPENDENT_ABSTRACT_CANDIDATE | Use product-null sections in finite coordinate charts and Lipschitz preservation of d-dimensional nullity. Polar integration remains an alternative. |
| M6.7 | M6.6, M4.3 | NATIVE_ADAPTER | At actual accessible endpoints use bounded-layer closure to exclude every bounded subsequence of regular witnesses. |
| DU01 | M4.3, M6.4 | CONDITIONAL_LOGIC | Use open admission and nonempty small-data ball to get first finite accessible endpoint if a nonzero datum is missing. |
| DU02 | DU01, M2.3 | CONDITIONAL_LOGIC | Full coverage iff no accessible endpoint iff full injectivity of specified retraction. |
| DU03 | M3.2 | NATIVE_ADAPTER | Glue compatible horizons or matched fixed-target QFB prefix/tail for the admitted datum. |
| EH01 | M5.2 | NATIVE_ADAPTER | Normalized log-amplitude evolution and skew-adjoint lift, including commutator signs. |
| EH02 | EH01 | CONDITIONAL_OPERATOR | Differentiate expectations of bounded observables, with the symmetrized covariance and sign. |
| EH03 | M4.1, M4.3, M6.7 | NATIVE_ESTIMATE_OPEN | Calibrate native weighted graph-energy numerator and nonzero trace lower bound; arithmetic/prime interpretation needs its own exact adapter. |
| EH04 | EH02, EH03 | CONDITIONAL_OPERATOR | Oriented divergent flux at an actual accessible endpoint, using the fixed Osgood primitive. This is necessity, not existence. |
| EH05 | EH04, DU02 | CONDITIONAL_LOGIC | Prove the equivalence/conditional no-escape logic for the AB63 locally bounded ambient majorant; AB63 itself remains open. |
| M9.1 | Independent core / external adapter | INDEPENDENT_FORCED_CANDIDATE | General-dimensional pressure-form quadratic residual algebra; zero-trace divergence-free deformation. |
| M9.2 | M9.1 | INDEPENDENT_FORCED_CANDIDATE | Additive action, inverse, and graph-fibre assertions with exact pressure/force conventions. |
| M9.3 | M9.1 | INDEPENDENT_FORCED_CANDIDATE | Construct explicit periodic shear and Euclidean curl-bump regular witnesses for all finite n>=2. |
| M9.4 | Independent core / external adapter | EXTERNAL_SEED_ADAPTER | Match pinned upstream seed definitions, viscosity, support, zero initial datum and competitor classes; independently verify exact import when authorized. |
| M9.5 | M9.4, M9.1 | FORCED_DIMENSION_ADAPTER | Periodic product extension with native n-D smooth uniqueness; do not derive n-D uniqueness from a 3D-only theorem. |
| M9.6 | M9.4, M9.1 | FORCED_DIMENSION_ADAPTER | Cylindrical R³×T^m finite transverse volume and source-class uniqueness, not pure R^(3+m). |
| M9.7 | M9.1, M9.4 | FORCED_FAMILY_ADAPTER | Apply prefix-supported deformations, retain exact tail and source admissibility, with distinct-force proof conditional on stated uniqueness. Product-domain instances consume M9.5/M9.6 separately. |
| M9.8 | M9.4 | SEPARATE_OPEN_SCOPE_EXTENSION | TFRL_n: pure Euclidean finite-energy transverse flat-residual lift through terminal time. Not a prerequisite of M9.1–M9.7 or M10. |
| M10.1 | M4.2 | FORCED_NATIVE_ADAPTER | Critical directional energy in the stated homogeneous pivot pairing; explicit norm/low-frequency conventions, actual forced equation, zero-state handling. |
| M10.2 | M10.1, M4.3 | FORCED_NATIVE_ADAPTER | Forced critical action continuation under the forcing hypotheses; homogeneous-to-inhomogeneous comparison must be calibrated where used. |
| M10.3 | M10.1 | SCALAR_CORE_PARALLEL | Scalar q'+rho q=0 and integral unit law can be built independently; full weighted velocity identity uses M10.1. |
| M10.4 | M10.3 | SCALAR_CORE_PARALLEL | Trace-class-valued measure and exact mass-one iff infinite action. Actual singularity implication additionally consumes M10.2. |
| M10.5 | M9.7, M10.4 | FORCED_MEASURE_ADAPTER | Tail identity, trace/resolvent/moments and support-root limit; no invariance for earlier restarts. |
| M10.6 | M4.1, M4.2, M10.1 | FORCED_NATIVE_ADAPTER | Separate forced cutoff budget and modified-flow continuation, including equality. Do not equate to M10.4. |
| M11.1 | Independent core / external adapter | OPTIONAL_FK | Finite wired sums and root relation. |
| M11.2 | M11.1 | OPTIONAL_FK | Limit using exact external sharpness and monotonicity assumptions. |
| M11.3 | M11.1, M10.4 | OPTIONAL_STRUCTURAL | Structural normalized-balance comparison only, not a proof of physical FK identification or a PDE–FK equivalence. |

## Closure boundaries

- AB63, GGH_C, GGH_O and TFRL_n remain open. AB64 is conditional.
- M9.8 is a separate scope extension, not a prerequisite of the other forced graph or measure results.
- No proof execution or new evidence promotion occurred.

[Machine-readable construction index](BRIDGE_CONSTRUCTION_INDEX.json) · [Source index](BRIDGE_SOURCE_INDEX.md) · [Static source headers](BRIDGE_SIGNATURE_INDEX.json)

[Detailed dossiers: 47/47](BRIDGE_DETAIL_INDEX.md)

## Additional required construction endpoint — Characterisation of GGH

| Endpoint | Target | Planning prerequisites | Status |
| --- | --- | --- | --- |
| CH01 | [GGH_H12_SIGMA_ZERO_SMALL_INCLUSION](../docs/CHARACTERISATION.md) | Periodic critical M4.1, M4.2, M4.5 | A-Tierable mathematical candidate; native adapters pending, NOT_RUN |

[Machine-readable CH01 dossier](GGH_CHARACTERISATION.json). The original 47 bridge rows are preserved. Total: 48 construction targets, 45 nonoptional and 3 optional. CH01a–c are internal planning slots; no new proof verification.

## Round 10 — periodic critical native refinement

[WR05C periodic native dossier](WR05C_PERIODIC_NATIVE_INDEX.md) · [Machine-readable index](WR05C_PERIODIC_NATIVE_INDEX.json). Additive scoped source and derivation index; preserves all previous rows and evidence.

## Round 11 — all-dimensional linear Stokes refinement

[WR05C all-dimensional linear dossier](WR05C_ALL_DIMENSIONAL_LINEAR_INDEX.md) · [Machine-readable index](WR05C_ALL_DIMENSIONAL_LINEAR_INDEX.json). Additive low-frequency and trace construction, with separate frozen metric calibration; no new theorem evidence.

## M4.2 — quantitative B-Tier native response derivation

[Reviewed mathematical derivation](M4_2_NATIVE_RESPONSE_B_TIER.md) · [Machine-readable target](M4_2_NATIVE_RESPONSE_B_TIER.json). Uses native Stokes estimates and the existing abstract finite-cell inverse to derive uniform bounded-layer response. Native instantiation and exact formal verification pending; no evidence or target-count change.

## M3.1 — B-Tier exact graph regularity derivation

[Reviewed mathematical derivation](M3_1_EXACT_GRAPH_REGULARITY_B_TIER.md) · [Machine-readable target](M3_1_EXACT_GRAPH_REGULARITY_B_TIER.json). Spatial translation and response inverse give higher-order persistence, smoothing and actual pressure readout; short-time contraction and finite-action continuation support M4.3/M4.4. Native realization pending; no evidence or target-count change.

## M5 — B-Tier native atlas and index-worthy endpoints

[Reviewed mathematical derivation](M5_NATIVE_ATLAS_B_TIER.md) · [Machine-readable supporting endpoint register](M5_NATIVE_ATLAS_B_TIER.json). Five additive subindices M5.2a–c and M5.3a–b; preserves AB38 and the 48 canonical construction targets. No new proof evidence.

## M6 — B-Tier critical-action and frontier derivation

[Reviewed mathematical derivation](M6_ACTION_FRONTIER_B_TIER.md) · [Machine-readable supporting endpoint register](M6_ACTION_FRONTIER_B_TIER.json). Five additive supporting indices M4.2a, M6.7a–c and M6.6a; 48 canonical targets and all historical evidence preserved.

## Scoped global coverage and stability — B-Tier derivation

[Reviewed mathematical derivation](SCOPED_GLOBAL_COVERAGE_B_TIER.md) · [Machine-readable supporting endpoint register](SCOPED_GLOBAL_COVERAGE_B_TIER.json). Six additive indices M4.3a, EH05a, M4.4a–d; 48 canonical targets and all historical evidence preserved. The all-dimensional coverage conjecture remains open.

## Global perturbative admission and finite-prefix certificate — B-Tier

[Reviewed mathematical derivation](GLOBAL_DEFECT_ADMISSION_B_TIER.md) · [Machine-readable supporting endpoint register](GLOBAL_DEFECT_ADMISSION_B_TIER.json). Seven additive indices M4.2b, M4.3b, M4.4e–i; 48 canonical targets, original CH01/modified-flow budget and all evidence preserved. No new Lean verification.

## Constructive entrypoints and dimensional extension amendment

[Constructive input tree and eight new edges](CONSTRUCTIVE_ENTRYPOINTS.md) · [Machine-readable register](CONSTRUCTIVE_ENTRYPOINTS.json). C1–C4 → D1–D4 → G1–G4; CE01–CE08 are additive, separately counted (four B-Tier derived, four open/partially open). Original 48 canonical targets and 23 supporting indices preserved; no evidence or project-goal change.

## Original periodic d=3 Ehrenfest obstruction — physical source layer

[Historical physical-time source and adapter index](EHRENFEST_T3_PHYSICAL_INDEX.md) · [Machine-readable register](EHRENFEST_T3_PHYSICAL_INDEX.json). Six source lanes EP01–EP06, three conditional adapter candidates EP07–EP09, exact historical root and eight directly retained audit entries. Separate from GGH log-amplitude EH01–EH05. Stopped witness open; no new proof evidence or canonical target-count change.

## Conjectural closure junction — GGH_C and GGH_O

[Common Galerkin-action junction and two open hypotheses](CONJECTURAL_CLOSURE_JUNCTION.md) · [Machine-readable register](CONJECTURAL_CLOSURE_JUNCTION.json). CJ01–CJ03 are common/conditional bridges, CJ-C and CJ-O are complementary open closure formulations of the existing M7/M8. Original canonical and support counts preserved; no new proof evidence.

## Native Lean cutout — extraction batch 1

[Native source workspace](../LeanCutout/README.md) · [Manifest and import frontier](../LeanCutout/MANIFEST.json). Thirteen original T³ Ehrenfest modules are extracted and text-readback checked. Working source references are redirected only for extracted identities; upstream exact pins and historical audit records remain provenance. No active build or verification change.

## Native Lean cutout — extraction batches 2–3

[Manifest and current dependency frontier](../LeanCutout/MANIFEST.json) · [Native workspace](../LeanCutout/README.md). All 30 original periodic Ehrenfest modules and all five previously indexed physical support modules have been copied and readback matched. All matching working source references are native. The root still awaits its transitive non-Mathlib imports. No new proof verification.

## Native Lean cutout — extraction batches 4–5

[Manifest and direct import links](../LeanCutout/MANIFEST.json) · [Dependency-first root import plan](../LeanCutout/EHRENFEST_T3_IMPORT_PLAN.json). Twenty-one further dependencies were extracted and readback matched. The exact upstream closure inventory lists 248 project modules in the root, of which 51 are copied, plus five copied auxiliary modules outside the root closure. The remaining 197 root modules include the current 31-module frontier. Native reference resolution is recorded for every copied dependency. No new proof verification.

## Native Lean cutout — extraction batches 6–8

36 dependency-first foundational modules copied and exact source text matched on readback. The native source and import references are registered (`!=!`); root inventory 87/248, 161 remaining. [Manifest](../LeanCutout/MANIFEST.json) · [Import plan](../LeanCutout/EHRENFEST_T3_IMPORT_PLAN.json). No new proof verification.
