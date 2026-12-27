# Project-wide endpoint index

**Repository:** `randogelist/attack-on-stokes`  
**Branch:** `main`  
**Indexed source snapshot:** `c26c2c52d7a382d2c22e40923c2e75bfb886d8d0`  
**Earlier scoped refresh:** `2d7daa20aabfb89b618fd04e6f6fdd90ffe02723` (GGDMRH construction only)  
**Prior scoped refresh:** `cdb19418d62b037ab15baf9ce5df737b0ce12854` (BA-089, Dirichlet GRH to M40 only)\
**Latest scoped refresh:** [MMSM under `CX_quantum_exclusion` at `b041e90`](MMSM_ENDPOINTS.md#native-evidence)\
**Frozen project goal:** `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`  
**Role:** canonical project-wide navigation and precedence index  
**Machine companion:** [`PROJECT_WIDE_ENDPOINT_INDEX.json`](PROJECT_WIDE_ENDPOINT_INDEX.json)

This is a registry of endpoint registries. It indexes the canonical surfaces
that own declarations, classifications, dependencies, source status, and exact
source-bound evidence. It deliberately does not copy every theorem row: leaf
declarations remain owned by package-local live manifests and current source.

Creating or updating this index establishes no Lean work pass, final
certification, database admission, theorem-binary publication, provider-pin
change, worker assignment, or project-goal change.

## Authority and precedence

When endpoint records disagree, use this order:

1. `PROJECT_GOAL.txt` for the frozen project goal.
2. Current source declarations and package-local live endpoint manifests.
3. Current machine-readable family registers.
4. Current human-readable family registers.
5. Global tier registers and supplements.
6. Historical source-bound evidence, archived receipts, and publication mirrors.

An exact historical work pass remains valid only for its recorded source,
package, target, request, worker, run, and attempt. Newer source does not inherit
that evidence automatically. A publication mirror never overrides canonical
package source.

## Coverage model

This index has two layers:

- **Current authority map:** this file and its JSON companion.
- **Leaf inventories:** the package-local manifests and tier registers linked
  below.

For exhaustive historical source extraction, use
[`../ENDPOINTS_BY_TIER.txt`](../ENDPOINTS_BY_TIER.txt). For current curated
classification, use
[`../ENDPOINTS_BY_TIER_CURRENT.txt`](../ENDPOINTS_BY_TIER_CURRENT.txt) and its
supplements. Neither overrides a newer package-local live manifest.

## AX / WA / WX classification overlay

The literal names in source are preserved. The project-wide index may add a
classification overlay without silently renaming declarations:

| Marker | Meaning |
|---|---|
| `AX-LIVE` | Visible Lean axiom or external theorem stub. |
| `AX-PACKAGE` | A structure inhabited by an existing visible axiom. |
| `WA-OPEN` | Open work assessed A-Tierable within the current project scope. |
| `WX-OPEN` | Open work not currently assessed A-Tierable within scope, or requiring an external, target-equivalent, or presently unsupported breakthrough. |
| `ID-CLOSED` | An identity or implication proved from its stated inputs; the inputs may remain uninhabited. |
| `ID-ADAPTER` | A projection, copy, or re-expression of another identity package. |
| `NATIVE-OPEN` | A native analytic, arithmetic, spectral, PDE, or object-identification provider remains open. |
| `TARGET` | Terminal conjecture or project goal; never inserted into AX merely to close itself. |

A literal source field named `WX_*` remains named `WX_*`; the overlay may mark
it `WA-OPEN` when the current assessment is that it is A-Tierable. Compilation,
packaging, or an equivalence theorem does not promote WA/WX to AX.

## Global registers

| Register | Role |
|---|---|
| [`../PROJECT_GOAL.txt`](../PROJECT_GOAL.txt) | Frozen goal and evidence boundary. |
| [`../README.md`](../README.md) | Repository overview and current package anchors. |
| [`ROOT_INPUT.md`](ROOT_INPUT.md) | Reduced routine-input contract and project-wide index entrypoint. |
| [`../ENDPOINTS_BY_TIER_CURRENT.txt`](../ENDPOINTS_BY_TIER_CURRENT.txt) | Principal current endpoint classification by tier. |
| [`../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_01.txt`](../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_01.txt) | Irrationality, Hardy–Littlewood, Collatz, Q41, and Yang–Mills continuation. |
| [`../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_02.txt`](../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_02.txt) | Collatz first-return and Goldbach continuation. |
| [`../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_03.txt`](../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_03.txt) | MasterPackage V33–V40, TPC moving tests, strengthened Hardy–Littlewood, initial Montgomery indexing, Apéry zeta(5), and Monster continuation. |
| [`../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_04.txt`](../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_04.txt) | Montgomery path consolidation and corrected ordinary/graded root classification. |
| [`../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_05.txt`](../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_05.txt) | AHVR historical donor, verified-at-r7 GDMRH receiver, and pending GDMRHCP root. |
| [`../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_06.txt`](../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_06.txt) | BA-089 uses the checked UniversalRR equivalence in the conditional M40 proof. |
| [`../ENDPOINTS_BY_TIER.txt`](../ENDPOINTS_BY_TIER.txt) | Historical full-source endpoint inventory; not current precedence authority. |
| [`../A-TIERABLE-AXIOMS.md`](../A-TIERABLE-AXIOMS.md) | Historical central AX/identity register. |
| [`../A_TIER/README.md`](../A_TIER/README.md) | A-Tier, soft-A, AX/WA/WX, and identity-atlas navigation. |
| [`../A_TIER/CURRENT_IDENTITY_INDEX.json`](../A_TIER/CURRENT_IDENTITY_INDEX.json) | Compact machine-readable current identity index. |
| [`../A_TIER/ENDPOINT_TIER_REGISTER.txt`](../A_TIER/ENDPOINT_TIER_REGISTER.txt) | Detailed human endpoint tier register. |
| [`../A_TIER/ENDPOINT_TIER_REGISTER.json`](../A_TIER/ENDPOINT_TIER_REGISTER.json) | Machine companion for the detailed endpoint tier register. |
| [`../A_TIER/EXTENDED_ENDPOINTS.json`](../A_TIER/EXTENDED_ENDPOINTS.json) | Extended machine endpoint inventory. |
| [`../A_TIER/A_TIERABLE_AXIOM_IDENTITY_ATLAS.json`](../A_TIER/A_TIERABLE_AXIOM_IDENTITY_ATLAS.json) | AX, identity, provider, and anti-circularity metadata. |
| [`../A_TIER/GLOBAL_AUDIT_TARGETS.json`](../A_TIER/GLOBAL_AUDIT_TARGETS.json) | Static audit-target manifest; it creates no execution request. |

## Main source packages and root architectures

| Surface | Role |
|---|---|
| [`../B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean`](../B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean) | Aggregate source and navigation root for the current MMSM/QUANTUM_EXCLUSION package. |
| [`../B-Tier-Lean-Tree-Mirror/README.md`](../B-Tier-Lean-Tree-Mirror/README.md) | Package contract and capstone navigation. |
| [`../B-Tier-Major-Major/StrongMeasuremanAtlas.lean`](../B-Tier-Major-Major/StrongMeasuremanAtlas.lean) | Strong Measureman generic source atlas. |
| [`../B-Tier.txt`](../B-Tier.txt) | Root GGH triple-closure research architecture; scoped B-Tier design, not the current MMSM goal register. |
| [`../A_TIER/FRONTDOOR.json`](../A_TIER/FRONTDOOR.json) | Exact source-bound FRONTDOOR certification/publication record. |

## Endpoint families

### 1. MMSM, QUANTUM_EXCLUSION, Strong Measureman, and GGH

| Surface | Canonical register |
|---|---|
| All-dimensional MMSM | [`MMSM_ENDPOINTS.json`](MMSM_ENDPOINTS.json) · [`MMSM_ENDPOINTS.md`](MMSM_ENDPOINTS.md) |
| QUANTUM_EXCLUSION | [`QUANTUM_EXCLUSION.json`](QUANTUM_EXCLUSION.json) · [`QUANTUM_EXCLUSION.md`](QUANTUM_EXCLUSION.md) · [`../docs/QUANTUM_EXCLUSION.md`](../docs/QUANTUM_EXCLUSION.md) |
| GGH main frontier | [`MAIN_FRONTIER.json`](MAIN_FRONTIER.json) |
| GGH endpoint summary | [`GGH_ENDPOINT.txt`](GGH_ENDPOINT.txt) |
| Strong Measureman theorem register | [`STRONG_MEASUREMAN_THEOREMS.json`](STRONG_MEASUREMAN_THEOREMS.json) |
| Current source package | [`../B-Tier-Lean-Tree-Mirror/README.md`](../B-Tier-Lean-Tree-Mirror/README.md) |
| Generic Strong Measureman source | [`../B-Tier-Major-Major/StrongMeasuremanAtlas.lean`](../B-Tier-Major-Major/StrongMeasuremanAtlas.lean) |

[`MMSM-PW-CX`](../PriorityBase/MMSMPhysical/MMSMPhysical/LocalNative/Deterministic/PW/main.lean) records the checked all-dimensional
equivalence. **MMSM is conditionally closed under `CX_quantum_exclusion`.**
The fixed Gaussian laws, native physical model and exact GGH trace identity
are constructed. The unconditional `MMSM-ALL` goal still requires proof of
zero defect for those laws at every positive viscosity.

### 2. GGH bridge construction and native-interface dossiers

| Register family | Human | Machine |
|---|---|---|
| Bridge register | [`BRIDGE_REGISTER.txt`](BRIDGE_REGISTER.txt) | — |
| Construction order | [`BRIDGE_CONSTRUCTION_INDEX.md`](BRIDGE_CONSTRUCTION_INDEX.md) | [`BRIDGE_CONSTRUCTION_INDEX.json`](BRIDGE_CONSTRUCTION_INDEX.json) |
| Detailed bridge dossiers | [`BRIDGE_DETAIL_INDEX.md`](BRIDGE_DETAIL_INDEX.md) | [`BRIDGE_DETAIL_INDEX.json`](BRIDGE_DETAIL_INDEX.json) |
| Interface inventory | [`BRIDGE_INTERFACE_INDEX.md`](BRIDGE_INTERFACE_INDEX.md) | [`BRIDGE_INTERFACE_INDEX.json`](BRIDGE_INTERFACE_INDEX.json) |
| Imported derivations | [`BRIDGE_IMPORT_DERIVATIONS.md`](BRIDGE_IMPORT_DERIVATIONS.md) | [`BRIDGE_IMPORT_DERIVATIONS.json`](BRIDGE_IMPORT_DERIVATIONS.json) |
| Native-source refinements | [`BRIDGE_NATIVE_SOURCE_REFINEMENTS.md`](BRIDGE_NATIVE_SOURCE_REFINEMENTS.md) | [`BRIDGE_NATIVE_SOURCE_REFINEMENTS.json`](BRIDGE_NATIVE_SOURCE_REFINEMENTS.json) |

These indexes describe construction targets and interfaces. They do not promote
open native adapters or paper derivations into verified theorems.

### 3. MasterPackage, Universal RH, PLSI, and arithmetic challengers

| Surface | Canonical register |
|---|---|
| MasterPackage source package | [`../master-package/README.md`](../master-package/README.md) |
| Publication mirror | [`../sieg-und-heil/README.md`](../sieg-und-heil/README.md) |
| Current canonical ledger | [`../sieg-und-heil/CANONICAL.json`](../sieg-und-heil/CANONICAL.json) · [`../sieg-und-heil/CANONICAL.md`](../sieg-und-heil/CANONICAL.md) |
| Current cross-family identity index | [`../A_TIER/CURRENT_IDENTITY_INDEX.json`](../A_TIER/CURRENT_IDENTITY_INDEX.json) |
| Grand RH / PLSI atlas | [`../A_TIER/GRAND_RH_PLSI_IDENTITIES.md`](../A_TIER/GRAND_RH_PLSI_IDENTITIES.md) |
| Current dependency graph | [`../A_TIER/CURRENT_DEPENDENCY_GRAPH_V16.md`](../A_TIER/CURRENT_DEPENDENCY_GRAPH_V16.md) |

`master-package` is canonical source. `sieg-und-heil` is a publication mirror,
although its package-local canonical ledger owns exact mirror/source evidence.

### Dirichlet GRH and M40

**[BA-089 · GRH-RR-M40](../rh-red/m40/GRH-RR-M40-B-Tier.md)** starts from
the [Universal Riemann Rebirth Resolvent](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/main.lean#L15-L26).
[Leaner 2](https://github.com/randogelist/test/actions/runs/51083588230/job/157734967888) checked the equivalence at every fixed shift above one half.
At shift $3/2$ the forward direction puts every centered root on the line.
The checked primitive Euler response uses the same completion. The paper
sums over characters, recovers the integrated prime sum by moments and
identifies the multiplicities used in the existing grid implication.

[Leaner 1](https://github.com/randogelist/test/actions/runs/51427380090/job/158911278104) checked
[the full implication](../rh-red/ba089/BA089/Main.lean) for every prescribed fresh tape.
The [Lean proof](../rh-red/ba089/README.md) derives both analytic inputs using
even samples. The final theorem uses the native check for 20,041 finite comparisons.
The [endpoint manifest](../rh-red/m40/ENDPOINTS.json) records the exact source
and the eleven earlier supporting jobs.

### 4. Hardy–Littlewood, Twin Prime, Montgomery, and Goldbach

| Surface | Canonical register |
|---|---|
| Hardy–Littlewood AX/WA/WX package | [`../attack-on-hardy-littlewood/README.md`](../attack-on-hardy-littlewood/README.md) |
| Twin Prime package | [`../attack-on-tpc/README.md`](../attack-on-tpc/README.md) |
| Twin Prime moving-test frontier | [`../attack-on-tpc/TRANSLATION_DUAL_FRONTIER.md`](../attack-on-tpc/TRANSLATION_DUAL_FRONTIER.md) |
| Twin Prime quarter-gap frontier | [`../attack-on-tpc/QUARTER_GAP_CONDITIONED_GRAM_FRONTIER.md`](../attack-on-tpc/QUARTER_GAP_CONDITIONED_GRAM_FRONTIER.md) |
| Montgomery package overview | [`../montgomery/README.md`](../montgomery/README.md) |
| Montgomery machine manifest | [`../montgomery/ENDPOINTS.json`](../montgomery/ENDPOINTS.json) |
| Montgomery / AM128 mathematical root | [`../montgomery/B-Tier.txt`](../montgomery/B-Tier.txt) |
| Strong Goldbach investigation | [`../Goldbach_conjecture/README.md`](../Goldbach_conjecture/README.md) |
| Current global continuation | [`../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_03.txt`](../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_03.txt) · [`../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_04.txt`](../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_04.txt) |

The qualitative fixed-system Hardy–Littlewood sector, TPC moving-coordinate
margins, quantitative Montgomery providers, and Goldbach reflection are
distinct endpoint families. No one is inferred from another without its
registered quantitative bridge. The canonical Montgomery path is lowercase
`montgomery/`; the case-only `Montgomery/` duplicate is retired for Windows/WSL
compatibility.

### 5. Collatz

| Surface | Canonical register |
|---|---|
| Package overview | [`../attack-on-collatz/README.md`](../attack-on-collatz/README.md) |
| Distribution frontier | [`../attack-on-collatz/frontier.json`](../attack-on-collatz/frontier.json) |
| Modulo-27 constructive route | [`../attack-on-collatz/constructive-27.json`](../attack-on-collatz/constructive-27.json) |
| Certificate spine | [`../attack-on-collatz/certificate-spine.json`](../attack-on-collatz/certificate-spine.json) |
| Certificate closure | [`../attack-on-collatz/certificate-closure.json`](../attack-on-collatz/certificate-closure.json) |

First-return equivalences, finite certificate checkers, and the global Collatz
conclusion are separate evidence levels.

### 6. Prime roots, minFac, Q41, factor extrema, and Monster

| Surface | Canonical register |
|---|---|
| Prime package overview | [`../attack-on-primes/README.md`](../attack-on-primes/README.md) |
| Factor-extrema index | [`../attack-on-primes/FACTOR_EXTREMA_INDEX.md`](../attack-on-primes/FACTOR_EXTREMA_INDEX.md) |
| Arithmetic identity atlas | [`../A_TIER/ARITHMETIC_COMPUTATIONAL_IDENTITIES.md`](../A_TIER/ARITHMETIC_COMPUTATIONAL_IDENTITIES.md) |
| minFac analytic atlas | [`../A_TIER/MINFAC_ANALYTIC_GP_IDENTITIES.md`](../A_TIER/MINFAC_ANALYTIC_GP_IDENTITIES.md) |
| Factor-extrema atlas | [`../A_TIER/FACTOR_EXTREMA_DUALITY_IDENTITIES.md`](../A_TIER/FACTOR_EXTREMA_DUALITY_IDENTITIES.md) |
| Universal Prime Monster organization | [`../Irrationality-operator/UNIVERSAL_PRIME_MONSTER_THEOREM/organisation.json`](../Irrationality-operator/UNIVERSAL_PRIME_MONSTER_THEOREM/organisation.json) |

Symbolic primality implications, fixed arithmetic certificates, numerical
residue production, and record-prime publication remain distinct endpoints.

### 7. Odd zeta and Apéry-style packages

| Surface | Canonical register |
|---|---|
| General odd-zeta conditional package | [`../attack-on-zeta-odd/B-Tier.txt`](../attack-on-zeta-odd/B-Tier.txt) |
| GGDMRH generalized definition and RH-type equivalence | [`GGDMRH_DEFINITION_B-TIER.txt`](../attack-on-zeta-odd/GGDMRH/GGDMRH_DEFINITION_B-TIER.txt) — paper-closed definitions; conjecture truth remains CX. |
| GGDMRH actual construction and selected-row frontier | [`GGDMRH_CONSTRUCTION_B-TIER.txt`](../attack-on-zeta-odd/GGDMRH/GGDMRH_CONSTRUCTION_B-TIER.txt) — GRH-conditional metric witnesses; prescribed odd-zeta construction WX-01 open. |
| AHVR and zeta(7) GDMRH endpoint register | [`../attack-on-zeta/ZETA7_GDMRH_CONDITIONAL/ENDPOINTS.json`](../attack-on-zeta/ZETA7_GDMRH_CONDITIONAL/ENDPOINTS.json) · [`GDMRHCP B-Tier dossier`](../attack-on-zeta/ZETA7_GDMRH_CONDITIONAL/GDMRHCP_B-TIER.txt) · [`Supplement 05`](../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_05.txt) |
| Self-contained zeta(7) package | [`../selfcontained zeta 7/README.md`](../selfcontained%20zeta%207/README.md) |
| Apéry zeta(5) overview | [`../APERY_ZETA_5/README.md`](../APERY_ZETA_5/README.md) |
| Apéry zeta(5) B-Tier root | [`../APERY_ZETA_5/B-Tier.txt`](../APERY_ZETA_5/B-Tier.txt) |
| Apéry zeta(5) machine index | [`../APERY_ZETA_5/INDEX.json`](../APERY_ZETA_5/INDEX.json) |
| Zeta calibration material | [`../attack-on-zeta/calibration/`](../attack-on-zeta/calibration/) |

Conditional linear-form, Hankel/Gram, HVR, spectral, and computational
certificate routes are not unconditional irrationality theorems.

### 8. FRONTDOOR, King, Royal Court, Links, and transcendence

| Surface | Canonical register |
|---|---|
| FRONTDOOR Specialisation 2 root | [`../Irrationality-operator/FRONTDOOR_SPECIALISATION_2/README.md`](../Irrationality-operator/FRONTDOOR_SPECIALISATION_2/README.md) |
| Endpoint list | [`../Irrationality-operator/FRONTDOOR_SPECIALISATION_2/endpoints/B-Tier.txt`](../Irrationality-operator/FRONTDOOR_SPECIALISATION_2/endpoints/B-Tier.txt) |
| Machine organization | [`../Irrationality-operator/FRONTDOOR_SPECIALISATION_2/organisation.json`](../Irrationality-operator/FRONTDOOR_SPECIALISATION_2/organisation.json) |
| King theorem | [`../Irrationality-operator/FRONTDOOR_SPECIALISATION_2/KINGS_THEOREM/B-Tier.txt`](../Irrationality-operator/FRONTDOOR_SPECIALISATION_2/KINGS_THEOREM/B-Tier.txt) |
| Royal Court identities | [`../Irrationality-operator/FRONTDOOR_SPECIALISATION_2/ROYAL_COURT_IDENTITIES/B-Tier.txt`](../Irrationality-operator/FRONTDOOR_SPECIALISATION_2/ROYAL_COURT_IDENTITIES/B-Tier.txt) |
| Links index | [`../Irrationality-operator/FRONTDOOR_SPECIALISATION_2/Links/README.md`](../Irrationality-operator/FRONTDOOR_SPECIALISATION_2/Links/README.md) |

Nested AX/WA/WX folders and native-package subindexes are leaf registers beneath
these package-level roots.

### 9. Yang–Mills transfer

| Surface | Canonical register |
|---|---|
| Package overview | [`../attack-on-ym/README.md`](../attack-on-ym/README.md) |
| Endpoint manifest | [`../attack-on-ym/endpoints.json`](../attack-on-ym/endpoints.json) |
| A-Tier identity atlas | [`../A_TIER/YANG_MILLS_TRANSFER_IDENTITIES.md`](../A_TIER/YANG_MILLS_TRANSFER_IDENTITIES.md) |

The physical continuum identification and vacuum-transfer estimates remain
separate from formal scalar receivers.

### 10. NSE, QFB/QFA, Fourierman, computability, and domain assembly

Use the current A-Tier atlases as the canonical family indexes:

- [`NSE_QFB_COMPUTABILITY_IDENTITIES.md`](../A_TIER/NSE_QFB_COMPUTABILITY_IDENTITIES.md)
- [`NSE_SMALLNESS_DECOMPOSITION_IDENTITIES.md`](../A_TIER/NSE_SMALLNESS_DECOMPOSITION_IDENTITIES.md)
- [`QNSED_QFA_CLOSURE_IDENTITIES.md`](../A_TIER/QNSED_QFA_CLOSURE_IDENTITIES.md)
- [`PRIORITY_FOURIER_GEOMETRY_IDENTITIES.md`](../A_TIER/PRIORITY_FOURIER_GEOMETRY_IDENTITIES.md)
- [`FOURIERMAN_ANALYTIC_PRIMITIVES_IDENTITIES.md`](../A_TIER/FOURIERMAN_ANALYTIC_PRIMITIVES_IDENTITIES.md)
- [`STRONG_MEASUREMAN_FIXED_LAW_IDENTITIES.md`](../A_TIER/STRONG_MEASUREMAN_FIXED_LAW_IDENTITIES.md)
- [`DIMENSION_DOMAIN_ASSEMBLY_IDENTITIES.md`](../A_TIER/DIMENSION_DOMAIN_ASSEMBLY_IDENTITIES.md)
- [`GGH_DENSITY_EHRENFEST_IDENTITIES.md`](../A_TIER/GGH_DENSITY_EHRENFEST_IDENTITIES.md)

## Native imports, execution, and evidence surfaces

| Surface | Role |
|---|---|
| [`native-imports/README.md`](native-imports/README.md) | Native-import navigation and exact-source integration boundary. |
| [`../CI_WORKFLOW.md`](../CI_WORKFLOW.md) | Compilation, worker-state, and evidence contract. |
| [`../ci/workflow.json`](../ci/workflow.json) | Machine-readable operational authority. |
| [`../native-kernel/`](../native-kernel/) | Native package sources and recipes; source presence is not a work pass. |
| [`STATE.json`](STATE.json) | Current endpoint/workflow state record. |
| [`STATE_done.json`](STATE_done.json) | Historical completed-state record; exact-source-bound. |

These surfaces are conditional inputs only when execution, compilation, native
imports, or evidence handling is in scope. Reading them does not start work.

## Historical and diagnostic surfaces

| Surface | Status |
|---|---|
| [`../ENDPOINTS_BY_TIER.txt`](../ENDPOINTS_BY_TIER.txt) | Historical exhaustive source inventory. |
| [`../B-Tier.txt`](../B-Tier.txt) | Scoped GGH research architecture. |
| [`netcup/`](netcup/) | Historical/retired operational receipts where present; no current execution authority. |
| [`STATE_done.json`](STATE_done.json) | Historical state, not current-source proof evidence. |

## Evidence vocabulary

| Marker | Meaning |
|---|---|
| `CERTIFIED_EXACT_REVISION` | Exact final certification/database record exists for the named binding. |
| `WORK_PASS_EXACT_REVISION` | Request-bound native work pass exists only at the named source binding. |
| `CURRENT_SOURCE` | Declaration is visible on current `main`; no compile claim follows. |
| `PREPARED_UNVERIFIED` | Source exists without a matching current native pass. |
| `UNKNOWN_REQUEST_RESULT` | A request exists without terminal request-bound evidence. |
| `B_TIER_DERIVATION` | Paper derivation or isolated formal architecture only. |

## Indexing rules

- A package-local live manifest owns its leaf declarations.
- Machine registers precede human summaries for the same current source.
- The global tier register classifies principal endpoints but does not replace
  package-local dependency detail.
- Literal source prefixes are preserved; WA/WX is an assessment overlay.
- Mirrors and historical receipts never override canonical current source.
- Equivalence theorems do not inhabit either side.
- Receiver theorems do not manufacture their AX/WA/WX providers.
- A source update does not inherit old work-pass or certification evidence.
- No endpoint count is asserted here because leaf indexes evolve independently.

## Refresh contract

Update this index when a new endpoint family is introduced, when a family
changes its canonical root register, when source/mirror precedence changes, or
when a new global tier supplement is added. Routine theorem additions remain
local to the owning family register.

No local Lean/Lake/kernel execution, hashing, worker assignment, compile
submission, or CI polling is part of this indexing operation.
