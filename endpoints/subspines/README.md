# B-Tier bridge subspines

Each of the 69 bridge assignments now has its own mathematical construction. Across the dossiers there are 205 local statements and 118 explicit dependencies between them. Open a bridge to see its input hypotheses, deductions, and the precise point where additional mathematics is needed. The 100 edges of the [inter-bridge schedule](../DIMENSIONAL_BRIDGE_GRAPH.md) connect the assignments to each other. [Main theorem statements](../MAIN_FRONTIER.json)

**Paper status.** 65 bridge conclusions follow on their registered inputs. 1 needs an additional hypothesis for the full target, and 3 have an open mathematical step. Status applies to the stated implication. Using it for a particular solution requires its hypotheses on that solution. Compiler evidence belongs to the exact declaration and revision recorded in the source register.

Each dossier also has a **Local Lean endpoint chain**. It names the cutout declaration used at each step, the identity reached, and the hypotheses or adapters still needed for closure. The reverse register lets you start from a Lean declaration and find every numbered step that uses it. [Lean cutout endpoint register](../SUBSPINE_CUTOUT_ENDPOINTS.md)

The **Lean formalization plan** at the end of each dossier links to its Lean source file and gives the names of the conclusion and each numbered step. The declarations are proposition definitions. Their proofs and native instantiations are tracked separately. Follow the statement link for its hypotheses and argument, then use the endpoint chain for the exact source declarations. The last column identifies the earlier local lemmas explicitly cited by that step. To see the same information as structured data, prepare the bridge's packet. [Example for M4.3](M4.3.md#lean-formalization-plan) · [Packet fields and usage](../../parallel-bridge-workflow/README.md#preparing-a-bridge-for-lean)

## Where to start

1. [WR05C-L1](WR05C-L1.md) constructs the real transverse Fourier scale and proves norm convergence of spectral cutoffs. The [periodic](M4.1T.md) and [Euclidean](M4.1R.md) constructions give the two physical Stokes inverses.
2. [CH01](CH01.md) carries the audited three-dimensional SmallH12 solution into a strict periodic GGH chart at its original radius. [D4-WIENER-READOUT](D4-WIENER-READOUT.md) gives the corresponding readout for the smooth periodic Wiener class in every dimension.
3. [D4-CRITICAL](D4-CRITICAL.md) constructs a domain-dependent diagonal energy bound, controls the low frequencies and restarts the physical solution from its critical trace. This result uses M4.2 and M3.1 on the chosen domain.

## Boundaries still carrying mathematical work

| Bridge | What the construction reaches | Missing input or conclusion |
| --- | --- | --- |
| [D1-TRANSFER](D1-TRANSFER.md) | Reduction of the A/B equivalence to two obstruction transfers | Both physical transfer directions for the claimed domains |
| [D3-QFB](D3-QFB.md) | Audited periodic 3D tail and gluing when a regular prefix overlaps that tail | A matching tail theorem with the declared quantifiers in the further dimensions or domains |
| [M9.6](M9.6.md) | Finite-energy cylinder lift and uniqueness under the relative-energy test | A comparison theorem for every competitor in the full registered cylinder class |
| [M9.8](M9.8.md) | Pure Euclidean cutoff and the resulting collar error | A finite-energy correction whose forcing extends smoothly at the terminal time, with competitor exclusion |

The terminal alternatives M7 and M8 retain their own existence questions. [EH05](EH05.md) derives the majorant/coverage equivalence on its inputs. To select a branch requires an independent majorant or an actual missing datum.

## Dossiers by mathematical role

An S-number identifies a statement within one bridge. Its **Uses** links are the direct earlier steps in that argument. A step without such links starts from the stated bridge inputs. Some targets have separate sufficient routes, such as a cofinal family or a compatible QFB tail. Each route keeps its own hypotheses.

### Stokes, response and reference density

| Bridge | Steps | B-Tier result |
| --- | ---: | --- |
| [M4.1 · GGH_NATIVE_STOKES_HILBERT](M4.1.md) | 3 | Derived on the registered inputs |
| [M4.2 · GGH_NATIVE_DUHAMEL_RESPONSE](M4.2.md) | 3 | Derived on the registered inputs |
| [M4.3 · GGH_NATIVE_BOUNDED_LAYER_CONTINUATION](M4.3.md) | 4 | Derived on the registered inputs |
| [M4.4 · GGH_NATIVE_HORIZON_ADAPTER](M4.4.md) | 4 | Derived on the registered inputs |
| [M4.5 · GGH_SMOOTH_CORE_CALIBRATION](M4.5.md) | 3 | Derived on the registered inputs |
| [WR05C-L1 · Weighted real solenoidal Fourier spaces](WR05C-L1.md) | 4 | Derived on the registered inputs |
| [WR05C-L5-TRACE · Strong trace for the native Hilbert triple](WR05C-L5-TRACE.md) | 3 | Derived on the registered inputs |
| [WR05C-L2T · Periodic Stokes on finite Fourier cutoffs](WR05C-L2T.md) | 3 | Derived on the registered inputs |
| [WR05C-L2R · Euclidean Stokes on bounded frequency bands](WR05C-L2R.md) | 3 | Derived on the registered inputs |
| [M4.1T · Periodic Stokes graph and its inverse](M4.1T.md) | 3 | Derived on the registered inputs |
| [M4.1R · Euclidean Stokes graph and its inverse](M4.1R.md) | 3 | Derived on the registered inputs |
| [M4.2T · Periodic critical Duhamel response](M4.2T.md) | 4 | Derived on the registered inputs |
| [M4.2R · Euclidean critical Duhamel response](M4.2R.md) | 4 | Derived on the registered inputs |
| [M4.5T · Periodic smooth data and trajectory density](M4.5T.md) | 3 | Derived on the registered inputs |
| [M4.5R · Euclidean smooth data and trajectory density](M4.5R.md) | 3 | Derived on the registered inputs |

### Representation, readout and smooth geometry

| Bridge | Steps | B-Tier result |
| --- | ---: | --- |
| [M1.1 · GGH_SMOOTH_READOUT_RESTRICTION](M1.1.md) | 3 | Derived on the registered inputs |
| [M1.2 · GGH_QUOTIENT_RETRACTION_SURJECTION](M1.2.md) | 3 | Derived on the registered inputs |
| [M2.1 · GGH_SMOOTH_QUOTIENT_READOUT](M2.1.md) | 2 | Derived on the registered inputs |
| [M2.2 · GGH_EXACT_ADMITTED_READOUT](M2.2.md) | 2 | Derived on the registered inputs |
| [M2.3 · GGH_ADMITTED_INJECTIVITY](M2.3.md) | 3 | Derived on the registered inputs |
| [M3.1 · GGH_EXACT_GRAPH_REGULARITY](M3.1.md) | 4 | Derived on the registered inputs |
| [M3.2 · GGH_REGULARITY_HORIZON_COMPATIBILITY](M3.2.md) | 3 | Derived on the registered inputs |
| [M5.1 · GGH_SMOOTH_SOLENOIDAL_FRECHET_LIE](M5.1.md) | 3 | Derived on the registered inputs |
| [M5.2 · GGH_NATIVE_SMOOTH_ATLAS_RESPONSE](M5.2.md) | 3 | Derived on the registered inputs |
| [M5.3 · GGH_TRANSPORTED_TANGENT_LIE_METRIC](M5.3.md) | 3 | Derived on the registered inputs |

### Density, accessible endpoints and terminal alternatives

| Bridge | Steps | B-Tier result |
| --- | ---: | --- |
| [M6.1 · GGH_SMOOTH_REFERENCE_HILBERT_DENSITY](M6.1.md) | 2 | Derived on the registered inputs |
| [M6.2 · GGH_LOCAL_TANGENT_HILBERT_DENSITY](M6.2.md) | 2 | Derived on the registered inputs |
| [M6.3 · GGH_ADMITTED_SMOOTH_DATA_DENSITY](M6.3.md) | 2 | Derived on the registered inputs |
| [M6.4 · GGH_OPEN_RADIAL_COMPONENTS_COUNTABLE](M6.4.md) | 2 | Derived on the registered inputs |
| [M6.5 · GGH_ACCESSIBLE_ENDPOINTS_BOREL](M6.5.md) | 2 | Derived on the registered inputs |
| [M6.6 · GGH_FINITE_SECTION_NULL_FRONTIER](M6.6.md) | 2 | Derived on the registered inputs |
| [M6.7 · GGH_NULL_FRONTIER_UNBOUNDED_WITNESSES](M6.7.md) | 3 | Derived on the registered inputs |
| [DU01 · GGH_MISSING_DATUM_FIRST_OBSTRUCTION](DU01.md) | 2 | Derived on the registered inputs |
| [DU02 · GGH_CONSTRUCTIVE_IFF_NOT_OBSTRUCTIVE](DU02.md) | 3 | Derived on the registered inputs |
| [DU03 · GGH_GLOBAL_BRANCH_ASSEMBLY](DU03.md) | 3 | Derived on the registered inputs |

### Ehrenfest identities on admitted rays

| Bridge | Steps | B-Tier result |
| --- | ---: | --- |
| [EH01 · GGH_NORMALIZED_EHRENFEST_GENERATOR](EH01.md) | 3 | Derived on the registered inputs |
| [EH02 · GGH_EHRENFEST_EXPECTATION_IDENTITY](EH02.md) | 2 | Derived on the registered inputs |
| [EH03 · GGH_ARITHMETIC_ESCAPE_EQUIVALENCE](EH03.md) | 3 | Derived on the registered inputs |
| [EH04 · GGH_EHRENFEST_INFINITE_FLUX_OBSTRUCTION](EH04.md) | 3 | Derived on the registered inputs |
| [EH05 · GGH_EHRENFEST_OSGOOD_BRANCH_EQUIVALENCE](EH05.md) | 3 | Derived on the registered inputs |

### Forced residuals, seeds and dimension transfer

| Bridge | Steps | B-Tier result |
| --- | ---: | --- |
| [M9.1 · FDSN_FORCED_GRAPH_IDENTITY](M9.1.md) | 3 | Derived on the registered inputs |
| [M9.2 · FDSN_ADDITIVE_ACTION_AND_FIBRES](M9.2.md) | 2 | Derived on the registered inputs |
| [M9.3 · FDSN_EXPLICIT_REGULAR_WITNESSES](M9.3.md) | 3 | Derived on the registered inputs |
| [M9.4T · FDSN_PERIODIC_THREE_DIMENSIONAL_SEED_ADAPTER](M9.4T.md) | 4 | Derived on the registered inputs |
| [M9.4R · FDSN_WHOLE_SPACE_THREE_DIMENSIONAL_SEED_ADAPTER](M9.4R.md) | 4 | Derived on the registered inputs |
| [M9.4 · FDSN_PINNED_R3_T3_SINGULAR_SEEDS](M9.4.md) | 2 | Derived on the registered inputs |
| [FDSN-PRODUCT · FDSN_COMPACT_TRANSVERSE_PRODUCT_OPERATORS_AND_ENERGY](FDSN-PRODUCT.md) | 3 | Derived on the registered inputs |
| [M9.5 · FDSN_PERIODIC_ALL_DIMENSIONAL_SUSPENSION](M9.5.md) | 3 | Derived on the registered inputs |
| [M9.6 · FDSN_R3_CYLINDRICAL_TRANSFER](M9.6.md) | 2 | Conditional on an additional hypothesis |
| [M9.7 · FDSN_PREFIX_SINGULAR_FAMILIES](M9.7.md) | 3 | Derived on the registered inputs |
| [M9.8 · FDSN_TRANSVERSE_FLAT_RESIDUAL_LIFT](M9.8.md) | 4 | Open beyond the deductions below |

### Forced energy and optional threshold comparison

| Bridge | Steps | B-Tier result |
| --- | ---: | --- |
| [M10.1 · FORCED_CRITICAL_DIRECTIONAL_ENERGY](M10.1.md) | 3 | Derived on the registered inputs |
| [M10.2 · FORCED_INTRINSIC_ACTION_CONTINUATION](M10.2.md) | 3 | Derived on the registered inputs |
| [M10.3 · FORCED_UNIT_COMPENSATION_IDENTITY](M10.3.md) | 2 | Derived on the registered inputs |
| [M10.4 · FORCED_TERMINAL_TRACE_ONE](M10.4.md) | 3 | Derived on the registered inputs |
| [M10.5 · FORCED_FDSN_TERMINAL_HERGLOTZ_INVARIANCE](M10.5.md) | 3 | Derived on the registered inputs |
| [M10.6 · FORCED_CLOSED_CRITICAL_ADMISSION_BUDGET](M10.6.md) | 4 | Derived on the registered inputs |
| [M11.1 · PC_FINITE_FK_UNIT_ROOT](M11.1.md) | 2 | Derived on the registered inputs |
| [M11.2 · PC_SHARPNESS_LIMIT](M11.2.md) | 2 | Derived on the registered inputs |
| [M11.3 · PC_GGH_STRUCTURAL_UNIT_GATE](M11.3.md) | 3 | Derived on the registered inputs |

### Imported theorem routes and critical admission

| Bridge | Steps | B-Tier result |
| --- | ---: | --- |
| [CH01 · GGH_H12_SIGMA_ZERO_SMALL_INCLUSION](CH01.md) | 4 | Derived on the registered inputs |
| [CH01-DATA · Import the periodic three-dimensional critical solution](CH01-DATA.md) | 3 | Derived on the registered inputs |
| [D1-TRANSFER · NSE_AB_DIMENSIONAL_EXTENSION](D1-TRANSFER.md) | 3 | Open beyond the deductions below |
| [D2-TORUS · ARITHMETICAL_CINF_SIGMA_DIMENSIONAL_PERIODIC](D2-TORUS.md) | 3 | Derived on the registered inputs |
| [D2-EUCLID · ARITHMETICAL_CINF_SIGMA_DIMENSIONAL_EUCLIDEAN](D2-EUCLID.md) | 3 | Derived on the registered inputs |
| [D3-QFB · QFB_DIMENSIONAL_EXTENSION](D3-QFB.md) | 4 | Open beyond the deductions below |
| [D4-WIENER · PERIODIC_ALL_DIMENSIONAL_WIENER_REGULARITY_INPUT](D4-WIENER.md) | 3 | Derived on the registered inputs |
| [D4-WIENER-READOUT · GGH readout of the periodic Wiener solution](D4-WIENER-READOUT.md) | 3 | Derived on the registered inputs |
| [D4-CRITICAL · CRITICAL_SMALL_DIMENSIONAL_EXTENSION](D4-CRITICAL.md) | 5 | Derived on the registered inputs |

