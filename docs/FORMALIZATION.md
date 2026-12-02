# GGH — Formalization and evidence

[← Repository overview](../README.md) · [Unforced tree](UNFORCED.md) · [Forced & optional tree](FORCED.md) · [Formalization & evidence](FORMALIZATION.md)

## Historical Netcup evidence

**Latest retained supporting work pass:** [46620944769](https://github.com/randogelist/attack-on-stokes/actions/runs/46620944769), exact source [bf74ecb…](https://github.com/randogelist/attack-on-stokes/tree/bf74ecb0636edbbbac47e8626a85629649b7c3ab).

| Compiled modules | Individually audited endpoints | Additional compiled declarations |
| :---: | :---: | :---: |
| **15** | **44** | **26** |

The 26 additional declarations were compiled but not separately designated for theorem-level axiom audit. They are not 26 further audited endpoints. The recorded result is **NETCUP_WORK_PASS**, not production certification, native PDE coverage, unconditional GGH or a retirement authorization. No new public Main or DU/EH subedge has been individually audited by these historical runs.

### Supporting spine and evidence chronology

| Netcup run | Exact tested source | Scope |
| --- | --- | --- |
| [46600150224](https://github.com/randogelist/attack-on-stokes/actions/runs/46600150224) | [910c506…](https://github.com/randogelist/attack-on-stokes/tree/910c5063e4754b3b7eeb2ca7093cd9ad40fd6327) | 13 modules; 31 designated audits; conditional spine |
| [46603265952](https://github.com/randogelist/attack-on-stokes/actions/runs/46603265952) | [bb6d99b…](https://github.com/randogelist/attack-on-stokes/tree/bb6d99b915ffdac787f5f8a8fad8a8e7f1cb3791) | 15 modules; 44 designated audits; abstract representation and retraction, including GGH_INJECTIVITY_IFF_CLOSURE (no axiom dependencies) |
| [46604876333](https://github.com/randogelist/attack-on-stokes/actions/runs/46604876333) | [0828341…](https://github.com/randogelist/attack-on-stokes/tree/0828341ed4f743f20d8f1aa45308a203eb13e738) | 44 audits; 6 extra compiled inverse-stability, density and topology declarations |
| [46606225197](https://github.com/randogelist/attack-on-stokes/actions/runs/46606225197) | [5e649ca…](https://github.com/randogelist/attack-on-stokes/tree/5e649cac572b1bcceb8283f5014ef50253b5a395) | 44 audits; 15 cumulative extras, including 9 finite causal cell inverse declarations |
| [46618951252](https://github.com/randogelist/attack-on-stokes/actions/runs/46618951252) | [5287a72…](https://github.com/randogelist/attack-on-stokes/tree/5287a726f615b4f0b42bfabe63a116936ed5b26b) | 44 audits; 21 cumulative extras, including 6 orthogonal causal cut declarations; 12 reused and 3 rebuilt modules |
| [46620944769](https://github.com/randogelist/attack-on-stokes/actions/runs/46620944769) | [bf74ecb…](https://github.com/randogelist/attack-on-stokes/tree/bf74ecb0636edbbbac47e8626a85629649b7c3ab) | 44 audits; 26 cumulative extras, including 5 finite spectral Stokes energy and mode-construction declarations |

All receipts remain scoped to their exact historical sources. The public indexing and this presentation do not promote evidence.

### Construction order

```mermaid
flowchart TD
    N["WR05C · Native Stokes completion and trace"]
    N --> H["M4 · Native Hilbert realization"]
    H --> S["M3 · Exact regularity readout"]
    S --> R["M1 · Surjective representation"]
    R --> F["M2 · Readout fidelity"]
    F --> L["M5 · Local Fréchet–Lie"]
    L --> D["M6 · Compatible density + frontier measure"]
    D -.-> B["DU / EH · Shared theorem support"]
    B -.-> O["AB63 / AB64 · Global coverage route"]
```

Current open native obligations include Fourier/Bochner completion, Stokes trace realization, native Sobolev product and causal-cut calibration, smooth chart compatibility and all-horizon assembly. The principal coverage estimate AB63 remains open; AB64 is its conditional no-escape theorem. AB11 and other indexed routes remain alternatives.

### Source organization

| Record | Purpose |
| --- | --- |
| [PROJECT_GOAL.txt](../PROJECT_GOAL.txt) | Frozen macro goal and representation scope |
| [GGH_ENDPOINT.txt](../GGH_ENDPOINT.txt) · [GGH.lean](../GGH.lean) | Original safe-Sobolev native root and Candidate 1 |
| [MAIN_FRONTIER.txt](../endpoints/MAIN_FRONTIER.txt) · [MAIN_FRONTIER.json](../endpoints/MAIN_FRONTIER.json) | Public M1–M11 architecture, DU/EH support and index migration |
| [FORCED_FRONTIER.txt](../endpoints/FORCED_FRONTIER.txt) | M9–M11 statements, examples and source qualifications |
| [EDGE_REGISTER.txt](../endpoints/EDGE_REGISTER.txt) · [BRIDGE_REGISTER.txt](../endpoints/BRIDGE_REGISTER.txt) | Original M/P/E endpoints and bridge register |
| [CRITICAL_ADMISSION.txt](../endpoints/CRITICAL_ADMISSION.txt) | Strict response, closed heat budget and layered admission |
| [RegularRepresentation.lean](../Spine/M07/RegularRepresentation.lean) · [RegularRetraction.lean](../Spine/M09/RegularRetraction.lean) | Abstract R01–R03 representation and R08–R13 retraction infrastructure |
| [NATIVE_REFERENCE_CALIBRATION.txt](../endpoints/NATIVE_REFERENCE_CALIBRATION.txt) | Finite causal cell, orthogonal cut and Stokes calibration |
| [ALL_DIMENSIONAL_CLOSURE_PLAN.txt](../endpoints/ALL_DIMENSIONAL_CLOSURE_PLAN.txt) | Seven closure packages, AB01–AB19 |
| [DIFFERENTIAL_CLOSURE.txt](../endpoints/DIFFERENTIAL_CLOSURE.txt) · [DIFFERENTIAL_CLOSURE_ENDPOINTS.json](../endpoints/DIFFERENTIAL_CLOSURE_ENDPOINTS.json) | AB20–AB64, preferred differential closure architecture |
| [Spine](../Spine/README.md) · [State](../endpoints/STATE.json) | Conditional source dependencies and evidence status |
| [CI on WSL-Leaner](../ci/README.md) | Primary target for source inspection, static import checks and package preparation |
| [Netcup archive](../ci/archive/netcup/README.md) · [lean-toolchain](../lean-toolchain) | Retired work-test configuration and the foundation used for the historical runs |

The frozen implementation M01–M07, AB01–AB64 and R/E/P indices are distinct from the public presentation order and remain unchanged. The original safe-Sobolev GGH root and finite-Gram Candidate 1 remain supporting infrastructure, not established native universal regularity.

The work passes above used Lean 4.33.0 and the recorded Mathlib revision on Netcup. New project CI targets WSL-Leaner on E:. Its private cache test used a separate fixture. A project proof result requires an authorized execution and a receipt for the exact target and revision. Production registration is unarmed. [Current runner scope](../ci/README.md)

