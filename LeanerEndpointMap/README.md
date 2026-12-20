# Leaner endpoint map

The [entry point](LeanerEndpointMap/main.lean) imports 51 existing declarations through 32 modules from 11 direct packages. This is a proposed list for reuse, selected for breadth of conclusion, explicit hypotheses and past native evidence. It is a scoped Lean 4.33.0 import check. The package uses the repository's NativeMathlib433 foundation.

The source review used [main at 1d00263680ef](https://github.com/randogelist/attack-on-stokes/tree/1d00263680efaa51603989e2bb7d72ff7a64d24a). The [shared inventory](https://github.com/randogelist/test/blob/c47fd0c127e678935c23c1b5f9515c8d0f2c0f67/README.md) reports file counts and samples. It does not expose a declaration table for every binary. The historical register covers different revisions and toolchains. A build can reuse imports or build missing ones. Its success alone cannot establish prior cache residency.

## How to read the map

The sole target is `+LeanerEndpointMap.main:leanArts`. Each group prints the type of every declaration and checks that it is a theorem whose transitive axioms belong to `propext`, `Classical.choice`, `Quot.sound`. The [check](LeanerEndpointMap/Spine/Audit.lean) rejects an unexpected axiom. An explicit hypothesis still has to be proved when applying the theorem. The main module also checks selected signatures against their intended propositions. Each row links to its Lean group and records the relevant historical source below. No row implies a new native pass or certification.

- F01 has a strict terminal record at its historical source. R01–R03 belong to the imported compact library. R04–R07 reuse compact arithmetic. These results do not supply a general Dedekind GRH hypothesis.
- P07 bundles eight arithmetic results. P08 still requires E09, and its real-tail conclusion also takes Dedekind GRH.
- T05 is functional. Z01–Z07 concern sequences or tests as the shift varies. D01 and D02 quantify over bounded tests. They do not prove numerical algebraic independence at an arbitrary fixed index.
- N01–N03 are numerical field-recovery results. N05–N07 and D04 are equivalences. D05 keeps the Hoffman premise explicit in this toolchain.
- S01–S10 retain the domain, solution class, viscosity, data and time restrictions of their Lean signatures.

## [Frontdoor](LeanerEndpointMap/Spine/Frontdoor.lean)

| ID | Lean declaration | Scope | Record |
|---|---|---|---|
| F01 | `NumberTheory.Frontdoor.frontdoor_native` | For each base b ≥ 2, the nested compact perfect irrational sets realize every dimension in [0,1]. | AT |
| F02 | `NumberTheory.Frontdoor.native_hausdorffMeasure_critical` | For 0 < s < 1 and b ≥ 2 the constructed set has positive finite s-dimensional Hausdorff measure. | ATi |

## [ZeroLines](LeanerEndpointMap/Spine/ZeroLines.lean)

| ID | Lean declaration | Scope | Record |
|---|---|---|---|
| R01 | `riemannHypothesis` | Compact dependency. The zeta zero-line statement with trivial zeros and s = 1 excluded. | CC |
| R02 | `LFunction_ne_zero_of_half_lt_re` | Every character of positive modulus. Re s > 1/2, excluding the principal pole. | CC |
| R03 | `LFunction_eq_zero_re` | Every Dirichlet character at positive modulus. Every zero in the open critical strip has real part 1/2. | CC |
| R04 | `RHRed.RadialOrbit.fixedBound` | One-sided eventual primeError bound for d prime in class 9239 mod 18480, with 0 < ε/6 and ε < 1/100. | RR |
| R05 | `RHRed.RadialOrbit.closedRH` | Project application of the fixed bound to the root RiemannHypothesis proposition. Uses compact arithmetic. | RR |
| R06 | `SemiNativeGRH.factorialProductLower` | Cyclotomic log-product lower bound at j! for j ≥ 3 with β = 1/2 + 1/(2j). | AH |
| R07 | `SemiNativeGRH.zeros_on_line` | All-character Dirichlet zero-line result via the factorial product. Shares compact inputs with the other routes. | SRC |

## [PrimeAnalysis](LeanerEndpointMap/Spine/PrimeAnalysis.lean)

| ID | Lean declaration | Scope | Record |
|---|---|---|---|
| P01 | `PriorityBase.AHVRPNT.principal_reconstruction` | Continued reconstruction and convergence against compactly supported continuous tests for the conductor-one principal character. | PR |
| P02 | `AHVR.PrimeReconstruction.HeatLink.PRINCIPAL_A21_A28_IFF_RH` | PrincipalPair ↔ RiemannHypothesis. | SRC |
| P03 | `AHVR.PrimeReconstruction.GP4D.GP_4D_ZETA_MOMENT` | For k ≥ 0 and Re s > 1, the conductor-one moment is an iterated four-dimensional Laplacian of the lifted negative logarithmic derivative. | SRC |
| P04 | `AHVR.PrimeReconstruction.GPExceedance.GP_EXCEEDANCE_LIMIT` | The spatial exceedance statistic tends to the mass of the union of shadow intervals. | SRC |
| P05 | `AHVR.PrimeReconstruction.GPExceedance.GP_EXCEEDANCE_RH_IFF` | RH ↔ the exceedance statistic tends to zero. | SRC |

## [PrimeArithmetic](LeanerEndpointMap/Spine/PrimeArithmetic.lean)

| ID | Lean declaration | Scope | Record |
|---|---|---|---|
| P06 | `RHRedPrimeRoot.fixed_log_root_window` | For M > 0 divisible by 4, a width H depending only on M works eventually for every fixed A and all k ≥ 2 with M^k ≤ U^A. The root is 1 mod M^k and U < log p ≤ U+H. | WIN |
| P07 | `FrontierPrime.Expanded.E01_through_E08` | Joint sieve, summability, splitting, degree, discriminant and Euler-product results. No GRH premise in this conjunction. | FP |
| P08 | `FrontierPrime.Expanded.FRONTIER_PRIME_FINAL_OF_E09` | Conditional. E09_Family supplies E02 and E03 and the implication CX_DedekindGRH → E15_RealTailStatement. | SRC |

## [Transcendence](LeanerEndpointMap/Spine/Transcendence.lean)

| ID | Lean declaration | Scope | Record |
|---|---|---|---|
| T01 | `NumberTheory.FrontdoorSpecialisation2.Hyper.ordinary_with_argument` | The argument and all translated primitive Dirichlet L-derivatives are jointly algebraically independent over ℂ as right-half-plane germs. | FD |
| T02 | `NumberTheory.FrontdoorSpecialisation2.Hyper.FDSP2_HYPERTRANSCENDENCE_TWIST` | Given a Twist, admissible code and b ≥ 2, all mixed jets are independent over the ordinary coefficient field. | FD |
| T03 | `NumberTheory.FrontdoorSpecialisation2.Hyper.FDSP2_CONTINUUM_DILATIONS` | For an admissible code at b ≥ 2, the untwisted family includes independent derivatives indexed by positive real dilations. | FD |
| T04 | `NumberTheory.FrontdoorSpecialisation2.FDSNArithmetics.FDSN_ARITHMETICS_PRIME_CRITERION` | Linear independence of the prime rows over ℂ implies algebraic independence in the Dirichlet convolution algebra. | SRC |
| T05 | `Secondgen.Admission.ZETA_FRONTIER` | All ordinary derivatives of all nonnegative even zeta translates are jointly algebraically independent over ℂ(s) as right-half-plane germs. | ZF |

## [OddRay](LeanerEndpointMap/Spine/OddRay.lean)

| ID | Lean declaration | Scope | Record |
|---|---|---|---|
| Z01 | `Secondgen.Admission.OZDIAsym.OddSpecialisation.jets_independent` | On every infinite A ⊆ ℕ all derivative and shift sequences are algebraically independent over ℂ(r) modulo finitely many indices. | ZO |
| Z02 | `Secondgen.Admission.ZETA_FRONTIER_ODD_SPECIALISATION` | Order-zero odd translates over ℂ(r) on every infinite set generate a domain whose fraction field has transcendence degree ℵ₀. | ZO |
| Z03 | `Secondgen.Admission.ZETA_FRONTIER_ODD_FINITE_COINCIDENCES` | A fixed R ∈ ℂ(r) agrees with ζ(2r+3) only finitely often off the poles of R. | ZO |
| Z04 | `Secondgen.Admission.OZDI_RATIONAL_SHIFT_ON_INFINITE` | All derivative sequences on any infinite index set over ℚ(r), with a domain and transcendence degree ℵ₀. | SRC |
| Z05 | `Secondgen.Admission.OZDI_asym` | Every fixed finite family of nonzero complex polynomial tests eventually clears (r+1)^(−2r) with a common tail. | ZA |
| Z06 | `Secondgen.Admission.OZDIAsym.FixedOrderZero.polynomial_leading` | Each nonzero polynomial in r with jet-test coefficients has a nonzero leading limit after exponential and power normalization. | ZT |
| Z07 | `Secondgen.Admission.OZDI_FIXED_ORDER_ZERO_finite` | Every fixed nonzero polynomial over ℂ[r] in a finite odd-zeta window vanishes only finitely often. | ZT |

## [Density](LeanerEndpointMap/Spine/Density.lean)

| ID | Lean declaration | Scope | Record |
|---|---|---|---|
| D01 | `Secondgen.Admission.OZDI_Density_One_unconditional` | Subpower exceptions and density one for the bounded moving box of integer polynomial tests, with the specified margin. | ZD |
| D02 | `Secondgen.Admission.OZDI_FIXED_ODD_DERIVATIVE_DENSITY_SHARP` | Consecutive derivatives at 3. For n ≥ 20 the height n/2 − 1 works with the prescribed degree cap and margin. The supremum of slopes is 1/2. | ZS |
| D03 | `Secondgen.Admission.ODD_ZETA_HEIGHT_OBSTRUCTION` | A nonzero integer polynomial vanishing at h distinct centered sites ζ(2j+3)−1, j ≥ 1, has height > 2^(h²+4h−1). | ZH |
| D04 | `Secondgen.Admission.ODD_ZETA_IRRATIONALITY_DENSITY_ONE_IFF_COVERS` | Irrationality density one ↔ nonzero integer covers with o(N) missed rational sites and log height o(N²). | ZH |
| D05 | `Secondgen.Admission.ODD_ZETA_IRRATIONALITY_COUNT_of_hoffman` | Conditional. PiOddIndependent → oddIrrCount N = N for every N. The upstream proof is outside this 4.33 import. | ZH |

## [Recovery](LeanerEndpointMap/Spine/Recovery.lean)

| ID | Lean declaration | Scope | Record |
|---|---|---|---|
| N01 | `OZDI.FixedPair.OZDI_FIXED_PAIR_RECOVERY` | For k ≥ 1 the derivative tails at 2k+1 and −2k generate the complete pair field and the reference field for every pair of cutoffs. | PAIR |
| N02 | `OZDI.FixedPair.three_neg_two` | Arbitrary finite deletions of the derivative lists at 3 and −2 still allow recovery of every ζ(2j+1), j ≥ 1. | PAIR |
| N03 | `OZDI.FixedPair.finite_block` | Any fixed finite subset of the reference field is recovered with a common finite derivative cutoff. | PAIR |
| N04 | `Secondgen.Admission.exists_pTransform_finite_window` | Finite-window recovery of the gradient and atomic transform with a uniform error estimate on each closed subdisk. | SRC |
| N05 | `Secondgen.Admission.algebraicIndependent_iff_ahvr_finite_inequality` | Numerical zetaJet independence over ℚ ↔ AHVRFiniteInequality. | SRC |
| N06 | `Secondgen.Admission.algebraicIndependent_iff_ahvr_scalar_log_rate` | Numerical zetaJet independence over ℚ ↔ log(ahvrScalarGrowth n)/n → 0. | SRC |
| N07 | `Secondgen.Admission.OZDI_FIXED_SHIFT_iff_dyadic` | At fixed r, order-zero independence over ℚ ↔ eventual dyadic separation for each nonzero rational polynomial. | ZT |

## [Fluid](LeanerEndpointMap/Spine/Fluid.lean)

| ID | Lean declaration | Scope | Record |
|---|---|---|---|
| S01 | `QuasiFeffermanB.QUASI_FEFFERMAN_B_COMPOSED` | Periodic 3D energy data, ν > 0. Existence and the smooth-tail, energy-equality and restart conclusions at their specified cutoffs. | QFB |
| S02 | `AttackOnStokes.QFAEquivalence3.qfa_from_qfb_datum` | Every qualifying periodic path after cutoff admits local whole-space mild approximations on each prescribed ball. | QFA |
| S03 | `AttackOnStokes.QFAEquivalence3.QFA_finite_horizon` | For ν,H > 0, sufficiently small H¹ data admit a common finite mild interval extending H beyond cutoff and uniqueness in the stated ball. | QFA |
| S04 | `AttackOnStokes.QFAEquivalence3.qfa_h1_local` | Local whole-space mild window for every solenoidal H¹ datum at positive viscosity. | QFA |
| S05 | `AttackOnStokes.QFAEquivalence3.qfa_energy_approximation` | Finite-energy data admit arbitrarily close mild approximations on positive windows whose durations may shrink. | QFA |
| S06 | `MethbokeAddon.QuasiFeffermanA.LerayHopf.exists_safe_h1_restart` | Safe H¹ restart from a supplied whole-space Leray–Hopf path for nonzero initial data and S,ν > 0. | PC |
| S07 | `MethbokeAddon.WeakFouriermanB.smooth_datum_maximal_classical_front_exists` | Smooth admissible periodic data have a maximal classical front, possibly with finite lifetime. | PC |
| S08 | `MethbokeAddon.EhrenfestObstruction.initial_front_eventual_canonical_enstrophy_bound` | Given a smooth front and an earlier horizon, all sufficiently large canonical cutoffs have uniformly bounded enstrophy there. | PC |
| S09 | `MethbokeAddon.QuasiFeffermanA.sum_norm_physicalH1SigmaSector_sq` | The six physical solenoidal H¹ sectors preserve the sum of squared norms. | PC |
| S10 | `MethbokeAddon.FDSNR3.phaseSlice_helicalPower` | The specified odd smooth compactly supported phase preserves each helical power of a real Schwartz field. | PC |

## Records at their original revisions

- **AT** [Strict A-Tier terminal record](../Irrationality-operator/FRONTDOOR_ATIER_TERMINAL.json) for `frontdoor_native` at `0ccf9f5b1a18d5a4b221d79dff5b31f9f96490e6`.
- **ATi** Critical-measure lemma named in the same [binary import](../Irrationality-operator/FRONTDOOR_ATIER_TERMINAL.json). The terminal certification names F01.
- **CC** Compact GRH dependency in the [native register](https://github.com/randogelist/test/blob/c47fd0c127e678935c23c1b5f9515c8d0f2c0f67/cache.txt), historical revision `728be16a` with its patch. [Upstream entry point](../LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/Main.lean) credits Levent Alpöge with Claude.
- **RR** [Radial work record](../rh-red/CLOSED_PRELEAN.md) at `e5ceac92`, [run 50583697624](https://github.com/randogelist/test/actions/runs/50583697624).
- **AH** [RemoteAHVR packet](../LeanCutout/CompilePackets/remote-goals.json), AHVRPNT upstream `b6290a8c`.
- **PR** Principal reconstruction in the [native register](https://github.com/randogelist/test/blob/c47fd0c127e678935c23c1b5f9515c8d0f2c0f67/cache.txt) at `fde3d800`.
- **WIN** [Prior prime-root package](../rh-red/prime-root/ERC-7dfc10426e.md) at `7dfc10426e`. Only the window module is imported here.
- **FP** [Joint E01–E08 check](https://github.com/randogelist/test/actions/runs/50690653559/job/156416999851) at `6389cbc9e805`.
- **FD** [FDSP₂ module record](../Irrationality-operator/FDSP2_HYPERTRANSCENDENCE/README.md) at `c82cc4f4`.
- **PAIR** [Fixed-pair record](../OZDI_FIXED_PAIR_RECOVERY/README.md) at `8317abe746`, [run 50443994332](https://github.com/randogelist/test/actions/runs/50443994332).
- **QFB** Underlying periodic tail theorem used by [QFAFromQFB](../PriorityBase/CanonicalIdentities/XRegular/QFAFromQFB.lean) and [PO07](../PriorityBase/PO07/PriorityBasePO07.lean).
- **QFA** [QFA work receipt](../PriorityBase/CanonicalIdentities/XRegular/qfa-worker-receipt.json) at `37fdf3fe`.
- **PC** Canonical identities from the [native register](https://github.com/randogelist/test/blob/c47fd0c127e678935c23c1b5f9515c8d0f2c0f67/cache.txt) at `4a8238de`.
- **SRC** Selected from source. No separate historical receipt is asserted for this row.
- **ZF** [OZDI_asym record](../OZDI_asym/README.md) at `5c087aec26`, [run 50506197708](https://github.com/randogelist/test/actions/runs/50506197708).
- **ZO** [OZDI_asym record](../OZDI_asym/README.md) at `943fd2ffc7`, [run 50509002042](https://github.com/randogelist/test/actions/runs/50509002042).
- **ZA** [OZDI_asym record](../OZDI_asym/README.md) at `d32b4db2a5`.
- **ZT** [OZDI_asym record](../OZDI_asym/README.md) at `cbaac7b86c`, [run 50439294928](https://github.com/randogelist/test/actions/runs/50439294928).
- **ZD** [OZDI_asym record](../OZDI_asym/README.md) at `3e646b344a`, [run 50437463500](https://github.com/randogelist/test/actions/runs/50437463500).
- **ZS** [OZDI_asym record](../OZDI_asym/README.md) at `09dd0ae70c`, [run 50438731787](https://github.com/randogelist/test/actions/runs/50438731787).
- **ZH** [OZDI_asym record](../OZDI_asym/README.md) at `c26bd461cd`, [run 50512317172](https://github.com/randogelist/test/actions/runs/50512317172).

## Reuse

[Copyable Lean list](Endpoints.lean) imports the combined surface and names every selection. [Machine-readable map](endpoints.json) lists the minimum selected import for each row and its package path. The historical references in this file do not apply to changed dependencies. Keep the work-check revision and request ID with any later freeze.
