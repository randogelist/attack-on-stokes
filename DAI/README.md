# DAI · Odd-zeta jets and polynomial relations

**Full OZDI remains open.** The [parent B-Tier register, §72](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6375) tracks three obligations. The [Taylor register](PAHVRPNT_GP_RR_TAYLOR_ORDERS_B-TIER.txt) studies the first one. The [reduced density result](OZDI_asym_B-TIER.txt) handles bounded tests on translated blocks.

| Start here | What you can check |
|---|---|
| [URH active endpoints](URH_ACTIVE_ENDPOINTS.md) | Five open project obligations under Galois Dedekind GRH. Start with O01. |
| [URH literature links](URH_LITERATURE_LINKS.md) | Historical six-root route, conditional Lean implications, native axiom reports and the remaining arithmetic identifications |
| [URH checks](URH_WX_NATIVE.md) | Native build receipts, axiom reports and hypotheses of the conditional reductions |
| [Six RH prime tests](#rh-prime-tests) | B-Tier papers on Dirichlet conductors, AHVRPNT, Dedekind zeta functions and polynomial sampling. |
| [Grand RH residual bound · R09](Grand_RH_Residual_Cross_B-TIER.txt) · [DirichletToGrand](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/DirichletToGrand/README.md) | [Pairwise returns and the common-index test](Grand_RH_Residual_Cross_B-TIER.txt#L5144-L5383) under full Dirichlet GRH, plus [a one-sided prime deficit criterion](Grand_RH_Residual_Cross_B-TIER.txt#L5384-L5591). WX01 and WX02 remain open. |
| [Polynomial root counts modulo primes](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY.md) · [B-Tier text](AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt) | The Dedekind zeta line law as a finite prime estimate, the principal AHVRPNT input and the remaining arithmetic comparison |
| [Radial prime-pair sign test](AHVRPNT_RADIAL_PRIME_PAIR_B-TIER.txt) · [Open estimate](AHVRPNT_RADIAL_PRIME_PAIR_B-TIER.txt#L77) | Sections 111–130 derive the pair criterion and give four finite checks for primes of the form $a^2+207b^2$. The sign estimate remains open. |
| [One-page argument](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6403-L6435) | Why the ordinary, Mangoldt and growth criteria detect the same obstruction |
| [Finite nonvanishing test](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6436-L6494) | An explicit error bound that can settle one polynomial at one stage |
| [Density of shifted jets](OZDI_SHIFTED_JET_DENSITY_B-TIER.txt) | Cofinite avoidance for fixed families, growing batches and Zariski density along every infinite subsequence |
| [Fixed reflected pair](OZDI_FIXED_PAIR_RECOVERY_B-TIER.txt) | Every pair of derivative tails at $2k+1$ and $-2k$ generates the full pair field. At $3,-2$ any finite deletion still leaves every odd zeta value in the field. [Paper](OZDI_FIXED_PAIR_RECOVERY.md) · [Lean theorem](https://github.com/randogelist/attack-on-stokes/blob/8317abe746ffdfed88a4f28df8e6f5e12f7abfed/OZDI_FIXED_PAIR_RECOVERY/OZDI_FIXED_PAIR_RECOVERY/main.lean#L36) · [Native pass on leaner-e-01](https://github.com/randogelist/test/actions/runs/50443994332/job/155646730587) |
| [Numerical independence at one fixed shift](../OZDI_asym/README.md#numerical-independence-at-one-fixed-shift) | [The external theorem](OZDI_LOGARITHMIC_DENSITY_HOFFMAN.md) gives $b=0$. [Lean criteria](https://github.com/randogelist/attack-on-stokes/blob/cbaac7b86c21a2a12614c5df6b3e1b8cc78b33c4/OZDI_asym/OZDI_asym/FixedOrderZero.lean#L29) characterize the corresponding uniform bound, an explicit finite-sum test and the growth of a scalar sequence. [Native check](https://github.com/randogelist/test/actions/runs/50439294928/job/155631498032) |
| [Order-zero odd-zeta sequence](../OZDI_asym/README.md#fixed-derivative-order-zero) | For any nonzero polynomial in the shift and a finite window of odd-zeta values, only finitely many shifts are zeros. [Lean theorem](https://github.com/randogelist/attack-on-stokes/blob/8a865270336a86d2545ef284ace3722d01bce858/OZDI_asym/OZDI_asym/FixedOrderZero.lean#L22) · [Native check](https://github.com/randogelist/test/actions/runs/50438405107/job/155628566825) |
| [Uniform bounds and independent shifts](OZDI_UNIFORM_DENSITY_B-TIER.txt) | A sharp exception count for bounded degree, the sample count it implies and growing integer tests at independently chosen arguments |
| [Positive density and growing families](OZDI_pos.md) | One set of primes controls increasing degree and height on common shifts. The unrestricted positive-density target stays open. |
| [Uniformity across common shifts](OZDI_pos_Uniformity.md) | The degree bound grows as a power of the shift. The paper also treats sparse polynomials with varying coefficients and gives an exact rank criterion over the rationals. |
| [Numerical logarithmic density from the Hoffman theorem](OZDI_LOGARITHMIC_DENSITY_HOFFMAN.md) | The published independence theorem gives $\rho=1$ for the requested $\rho/2$ bound. [E-01](https://github.com/randogelist/test/actions/runs/50449091750/job/155662967718) checked the deduction. The upstream import awaits a compatible build. The KING determinant meets the threshold from $N=12$ on paper. |
| [Numerical odd-zeta density via KING](OZDI_KING_PROJECTION_BOUND.md) · [B-Tier register](OZDI_KING_PROJECTION_BOUND_B-TIER.txt) | The paper removes the rank factor in the projection height bound and rules out the former rank-weighted estimate. The independent KING route requires an arithmetic estimate for prefixes or disjoint blocks. |
| [Local heights and odd-zeta transcendence density](OZDI_KING_Local_Heights_B-TIER.txt) | **Internal route open.** A nonzero integer polynomial vanishing at $h$ distinct values $\zeta(2j+3)-1$ for $j\ge 1$ has coefficient height above $2^{h^2+4h-1}$, regardless of degree. [WX-01](OZDI_KING_Local_Heights_B-TIER.txt#L698) identifies the uniform estimate needed for lower density $\rho/2$. |
| [Density one for growing tests](OZDI_Density_One.md) · [B-Tier register](OZDI_Density_One_B-TIER.txt) · [Separated samples](OZDI_Density_One_Separated.md) | One density-one set passes every admissible test at each shift. The [unconditional Lean theorem](https://github.com/randogelist/attack-on-stokes/blob/3e646b344a9b9357acf03839dfbaa317d16d7cf0/OZDI_asym/OZDI_asym/DensityOne.lean#L189) passed its [native work check](https://github.com/randogelist/test/actions/runs/50437463500/job/155625504895) on `leaner-e-02`. |
| [Conditional Lean result](PNT_DAI_OZDI_PRELEAN_PREFIX.txt#L532-L590) | Exactly which hypotheses the verified implication takes |
| [Native work receipts](PAHVRPNT_GP_RR_TAYLOR_ORDERS_B-TIER.txt#L540-L628) | Source revisions and job identifiers for the principal AHVRPNT module |

## One target and three open obligations

For $k,m\ge 0$ let $Z_{k,m}=\zeta^{(m)}(2k+3)$. **OZDI** means algebraic independence of this entire numerical family over $\mathbb Q$. Its $m=0$ restriction implies individual odd-zeta irrationality. Independence of functions before evaluation is a separate question.

For a rational polynomial $P$ on any finite block, write $g=\nabla P(Z)$. A **regular relation** has $P(Z)=0$ and $g\ne0$. If any nonzero relation exists, one of least degree is regular. Otherwise a nonzero partial derivative would be a relation of smaller degree. This explains why proving $P(Z)=0\Rightarrow g=0$ universally would settle the problem.

| Parent ID | What remains to prove | Where to work |
|---|---|---|
| WX-PNT-DAI-01 | Derive the vanishing of the response for every relation from independent arithmetic or analytic inputs. | [Admission](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L96-L133) · [equivalent tests](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6375) |
| WX-PNT-DAI-02 | Identify the actual AHVRPrimeMoments instance with the canonical data and prove the consumer adapter. | [Moment reconstruction](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L134-L172) · [source attachment](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L3437) |
| WX-PNT-DAI-03 | Reconcile PrimeRowsIndependent with the exact source revision and obtain native evidence. | [Prime rows](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L202-L233) · [Joint modules](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L3411-L3436) |

The first item is the mathematical obstruction. The other two track the chosen implementation. **WX counts belong to the named target.** The eight [provider tasks](B-Tier.txt#L646-L697) and the one Taylor obligation overlap this work. Adding those counts would double-count problems.

## How the tests fit together

Fix $P$ and set $b(n)=\sum_{k,m}g_{k,m}n^{-2k-3}(-\log n)^m$. Both channels read this same gradient.

| Channel | Arithmetic input | What forces $g=0$ |
|---|---|---|
| Ordinary GP / PFA | All $n\ge1$, including the value term at 1 | Removability at the integer squares in [the ordinary resolvent](B-Tier.txt#L18100-L18178) |
| Principal AHVRPNT | $\Lambda(n)b(n)$ on prime powers | Vanishing of the [Dirichlet transform](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L173-L233) on $\Re s>1$ |
| Finite centered response | One finite binomial reading $R_N(P)$ at the diagonal index $N$ | For a relation, [absolute summability](PAHVRPNT_GP_RR_TAYLOR_ORDERS_B-TIER.txt#L870) after weighting by $(9/4)^N$ |

The weights and transforms differ. A single vanishing shift for a particular $P$ need not force its gradient to vanish. The [adaptive theorem](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L5565-L5652) uses the hypothesis on the **whole relation ideal**. The admission hypothesis CX_PNT_DAI has the strength of the target on canonical data. Classical RH alone has not supplied that implication.

### Which finite test to use

| Question | Test | Scope |
|---|---|---|
| Is this one value nonzero? | [GP energy](PAHVRPNT_GP_RR_TAYLOR_ORDERS_B-TIER.txt#L111) or the [explicit centered error bound](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6436) | One strict pass suffices. Failure at a stage is inconclusive. |
| Is the Taylor order one? | [Two thresholds on the same reading](PAHVRPNT_GP_RR_TAYLOR_ORDERS_B-TIER.txt#L755) | For each fixed polynomial the classification is eventually correct. A singular relation has order at least two. |
| Can the coefficients be chosen after seeing a window? | [Uniform exception count, §§1–5](OZDI_UNIFORM_DENSITY_B-TIER.txt#L6) | For $M$ monomials through a fixed degree, each complex polynomial has at most $M-1$ late failures at a common normalized margin. |
| Can the degree and height grow together? | [Independent shifts, §7](OZDI_UNIFORM_DENSITY_B-TIER.txt#L240) | A density-one set of tuples passes every test in a growing integer family. The coordinates here use independent shifts. |
| Can many shifted blocks pass together? | [OZDI_asym, §§1–5](OZDI_asym_B-TIER.txt) | Fixed pattern and degree, height at most $e^{cr}$. At most $O_{I,D}(\log(2+L))$ shifts are exceptional in any interval of length $L$. |

The last result gives one sufficient stage per good shift for the entire tested box. It leaves unrestricted independence at a specified shift open.

For a **common shift**, [OZDI_pos](OZDI_pos.md) and [its uniformity extension](OZDI_pos_Uniformity.md) also let degree and height grow together. For example, at $(\zeta(2r+3),\zeta'(2r+3))$ all nonzero integer polynomials of degree at most $\lfloor R^{1/105}\rfloor$ and height at most $e^{\sqrt R}$ are simultaneously nonzero outside $O(R^{3/4})$ shifts in $[R,2R)$. The proof is on paper. Section 6 of the extension identifies the rank estimate still needed for unrestricted positive lower density.

The [sample estimate](OZDI_UNIFORM_DENSITY_B-TIER.txt#L215) allows a different polynomial for each sample of shifts. For fixed degree $D$, taking the sample size to be the number of monomials gives a failure fraction $O_{I,D}(1/L)$. The [positive lower density criterion](../OZDI_NONFULL_DENSITY_EQUIVALENCE/README.md) requires a single sample size for arbitrarily large degrees at each fixed prefix length.

## Research notes by purpose

| Purpose | Read in this order |
|---|---|
| Explore the URH visualizations | [URH fractals and Laplacian slices](URH_FRACTALS_B-TIER.txt) · [Interactive gallery](https://randogelion.xyz/fractals/lean-forms/urh/) · [Split-prime weights and the zeroth Laguerre moment](URH_FRACTALS_B-TIER.txt#L1508) |
| Trace the URH receiver | [Active proof](URH_ACTIVE_ENDPOINTS.md) · [Original six inputs](URH_FRACTALS_B-TIER.txt#L1470) · [Direct descent](URH_FRACTALS_B-TIER.txt#L1597) · [Remaining Hecke objects](URH_FRACTALS_B-TIER.txt#L1621) · [R03 native evidence](URH_R03_HECKE.md#native-evidence). The family identifications remain hypotheses. |
| Compare RHRed proof sizes | [Endpoint overlap and ERC](RHRED_ENDPOINT_OVERLAP_B-TIER.txt) · [Cost inside a URH receiver](RHRED_ENDPOINT_OVERLAP_B-TIER.txt#L439) · [Eight suppliers in three applications](../rh-red/urh-receiver/README.md). The [Worker 4 comparison](../rh-red/reasoning%20traces/ODD_ZETA_TO_URH_WX06_AND_RHRED_B-TIER.txt#L867-L948) measured 2,189 fewer records for the standalone radial proof. |
| Follow the conditional argument | [Merged P-admission and GP/HVR argument](PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md) → [Mangoldt moment calculation](P_ADMISSION_MANGOLDT_MOMENT_HVR_DERIVATION.md) → [tangent interpretation](P_ADMISSION_ZARISKI_TANGENT_SHIFT_CRITERION.md) |
| Recover a gradient from shifts | [Discrete ordinary shifts, including the channel correction](PNT_DAI_DISCRETE_SHIFT_ADMISSION.md) → [finite detector](PNT_DAI_AHVR_FINITE_SHIFT_DETECTOR.md) → [arbitrary late shifts](PAHVRPNT_Arbitrary_Shifts.md) |
| Compare the spectral constructions | [Completed-zeta correction](PNT_DAI_COMPLETED_ZETA_LOGDERIVATIVE_AHVR_BRIDGE.md) → [RR and Herglotz proposal](P_ADMISSION_AHVRPNT_RR_HERGLOTZ_INTERTWINER.md) → [interface audit](AHVRPNT_RR_P_ADMISSION_INTERFACE_AUDIT.md) → [principal circle calculation](AHVR_PRINCIPAL_CIRCLE_AND_FINITE_SHIFT_TRANSFER.md) |
| Compare growth criteria | [Multiplicity](PAHVRPNT_Multiplicity.md) → [subexponential growth](PAHVRPNT_Subexponential_Growth.md) → [RH-type admission and the second Li coefficient](PAHVRPNT_RH_Admission.md) → [Taylor orders and field descent](PAHVRPNT_GP_RR_TAYLOR_ORDERS_B-TIER.txt#L250) |
| Check proposed inputs | [GP, KING and spectral constructions](B-Tier.txt) · [RH and square-pole admission](RH_AHVR_GP_SQUARE_POLE_CLOSURE_B-TIER.txt) · [cofinal QQRH windows](DAI_B-TIER.txt). The last file treats fixed-test convergence only. |
| Check foundational results | [Ten identities](FOUNDATIONAL_A_TIER_DESIRED_IDENTITIES_B-TIER.txt) · [arithmetic differential independence](ARITHMETIC_DIFFERENTIAL_INDEPENDENCE_B-TIER.txt) · [FDSP function families](DAI_FDSP_B-TIER.txt). Their local completion states do not settle specialization at $Z$. |

## RH prime tests

[R09, sections 72–81](Grand_RH_Residual_Cross_B-TIER.txt#L4950-L5621) combines these six B-Tier papers. Under full Dirichlet GRH each pair of the three tests recurs. Simultaneous passage at unbounded levels remains open. See the [WX01 and WX02 register](Grand_RH_Residual_Cross_B-TIER.txt#L5715-L5835) for the assumptions and remaining estimates.

| Endpoint | Paper | Main result |
|---|---|---|
| [Dirichlet characters](../The_end_of_rh/DirichletGRH/README.md) | [Returns to prescribed levels](Conductor_Returns.md) | A growing range of levels is reached in every sufficiently late power interval. The real primitive characters of conductors 3, 4, 5 and 8 give unconditional cases. |
| [Higher conductors](../rh-red/prime-root/RHRedPrimeRoot/HigherDirichlet/main.lean) | [Prime averages at exact conductor](Dirichlet_Conductor_Averages.md) | Möbius inversion isolates each conductor. A one-sided average tests its line law, under which twisted averages recover total multiplicities. |
| [AHVRPNT](../langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffClosure.lean#L77-L97) | [Compact prime tests](AHVRPNT_Compact_Tests.md) | Every nonzero nonnegative continuous compact test detects the full displacement. The formula also accounts for cancellation in signed tests. |
| [Dedekind RH](../The_end_of_rh/DedekindRH/README.md) | [Integer recurrence and splitting moments](Dedekind_Integer_Moments.md) | One integer sequence per field encodes zero multiplicities and joint splitting distributions. |
| [Finite-image factors](Grand_RH_Residual_Cross_B-TIER.txt#L4511-L4679) | [Gaussian prime runs](Gaussian_Prime_Runs.md) | The longest passing run measures zero displacement for any fixed field. Section 5 controls the edges of individual runs. |
| [Grand RH square criterion](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/DirichletToGrand/main.lean#L101-L116) | [Polynomial zero sampling](Polynomial_Zero_Sampling.md) | Samples at $h(j)-1$ recover the nearest zero radius and total nearest multiplicity for every admissible function exactly when $h$ has a root modulo every positive integer. |

## Lean evidence and source boundaries

- [Shifted jets, §§5–6](OZDI_SHIFTED_JET_DENSITY_B-TIER.txt) records the [OZDI_asym builds](../OZDI_asym/README.md) for fixed families and growth at **d32b4db2a5** and for [uniform density and sequence independence](https://github.com/randogelist/attack-on-stokes/blob/39a65fc95e4c8e789523421be5ec49aebe694d61/OZDI_asym/OZDI_asym/Density.lean) at **39a65fc95e**. The [uniform bounds](OZDI_UNIFORM_DENSITY_B-TIER.txt) and [height-controlled theorem](OZDI_asym_B-TIER.txt) have separate paper proofs.
- [Historical conditional receiver](PNT_DAI_OZDI_PRELEAN_PREFIX.txt#L532-L590) at **2561c482e6** takes annihilation, reconstruction, summability and prime-row independence explicitly. Its pass applies to that prefix.
- [Principal AHVRPNT](https://github.com/randogelist/attack-on-stokes/blob/a4f8c9c8eb8955ba45bf17e37a307bed1b13e839/secondgen/PreLean/Spine/Admission/PAHVRPNT.lean) has **17 matched successful source revisions** in the [receipt table](PAHVRPNT_GP_RR_TAYLOR_ORDERS_B-TIER.txt#L540). These include the [paired readings](https://github.com/randogelist/attack-on-stokes/blob/a4f8c9c8eb8955ba45bf17e37a307bed1b13e839/secondgen/PreLean/Spine/Admission/PAHVRBRExamples.lean). The rank and schedule consequences retain CX_BR, the infinite rational rank of $1,\zeta(3),\zeta(5),\ldots$.
- [Current secondgen source](../secondgen/PreLean/Spine/Admission/PAHVRPNT.lean) can advance beyond a receipt. The [coefficient extraction source](../secondgen/PreLean/Spine/Admission/PAHVRBRExtraction.lean) and [standalone Taylor candidate](PAHVRPNT_TaylorBridge.lean) lie outside the listed builds. The [secondgen register](../secondgen/P_NATIVE_IDENTIFIED_B-TIER.txt) tracks its own evidence.

**AX** denotes an available endpoint identity, **CX** an explicit conjectural input, **BX** a derivation completed on paper and **WX** an open obligation. A native work pass is scoped to the recorded revision, module and assumptions.

## Where updates belong

Keep parent obligations in [§72](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6375), finite proofs and PAHVRPNT receipt details in [the Taylor register](PAHVRPNT_GP_RR_TAYLOR_ORDERS_B-TIER.txt), and shifted bounds in [the reduced register](OZDI_asym_B-TIER.txt). Existing section numbers are preserved. Use a section title or a line link when citing repeated numbers in older records. The [historical zero-spelling path](P_ADMISSION_AHVRPNT_RR_HERGL0TZ_INTERTWINER.md) points to the Herglotz note.
