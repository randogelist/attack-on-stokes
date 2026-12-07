# A_TIER register

**Branch:** `main`  
**Role:** navigation and source-bound evidence separation  
**Project goal:** unchanged — `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`

This directory separates five different objects that must not be conflated:

1. human-readable A-Tierable axiom and strong-identity registers;
2. machine-readable dependency metadata;
3. prepared native dependency-audit surfaces;
4. exact source-bound certification/publication records;
5. future proof-recovery and axiom-elimination work.

## Files

| File | Role | Evidence boundary |
|---|---|---|
| [`../A-TIERABLE-AXIOMS.md`](../A-TIERABLE-AXIOMS.md) | Central human-readable register for the canonical AX batch, major equivalence atlases, MASTER_PACKAGE, MMSM, QUANTUM_EXCLUSION, and GGH. | Static source register only. |
| [`UNIVERSAL_GRAND_DEDEKIND_AXIOMS.md`](UNIVERSAL_GRAND_DEDEKIND_AXIOMS.md) | Addendum for noncentral target-backed and design-stage axioms, including the selected Universal–Grand–Dedekind six-node chain. | Static dependency register only. |
| [`GRAND_RH_PLSI_IDENTITIES.md`](GRAND_RH_PLSI_IDENTITIES.md) | Strong Poisson–Lelong, PLSI, prime-Laguerre, Fourier, circle-moment, AAUR, Taylor, and completed Grand-RH identities, including the raw normalized-HVR obstruction. | Conditional identity catalogue; no actual all-automorphic provider is supplied. |
| [`STRONG_IDENTITY_ROOTS.json`](STRONG_IDENTITY_ROOTS.json) | Machine-readable theorem-root index. Each entry records the exact declaration, source, status class, statement, load-bearing inputs, and limitation. | Static source index; it does not replace a kernel audit or prove provider inhabitation. |
| [`AXIOM_ELIMINATION_ROADMAP.md`](AXIOM_ELIMINATION_ROADMAP.md) | Proof-recovery order from finite identities and source reconnection through object identification, cross-family bridges, MASTER_PACKAGE work inputs, MMSM providers, and native GGH. | Planning document; no theorem or worker evidence. |
| [`DEPENDENCY_GRAPH.md`](DEPENDENCY_GRAPH.md) | Mermaid and text graphs for the canonical AX layer, MasterPackage, Universal–Grand–Dedekind, TPC, Goldbach, PLSI/Grand RH, MMSM/QE, GGH, and evidence stages. | Visualization only; dashed/open/AX edges remain premises. |
| [`A_TIERABLE_AXIOM_IDENTITY_ATLAS.json`](A_TIERABLE_AXIOM_IDENTITY_ATLAS.json) | Machine-readable inventory of 27 central and extended visible axioms, 15 identity atlases, local axiom groups, open providers, and anti-circularity rules. | Metadata only; not a kernel audit. |
| [`GLOBAL_AUDIT_TARGETS.json`](GLOBAL_AUDIT_TARGETS.json) | Machine-readable registration of four prepared focused dependency-audit targets and their future immutable submission requirements. | No current worker assignment and no compile request created. |
| [`FRONTDOOR.json`](FRONTDOOR.json) | Existing source-bound FRONTDOOR certification/publication record. | Applies only to its exact theorem, source commit, package, certificate, database admission, and publication binding. It does not certify the registers or any unrelated theorem. |

## Machine-readable split

The two JSON registers serve different purposes:

```text
A_TIERABLE_AXIOM_IDENTITY_ATLAS.json
  = inventory of visible AX declarations, identity packages, local admissions,
    open providers, and anti-circularity rules.

STRONG_IDENTITY_ROOTS.json
  = exact theorem-root index for the strongest equivalences, closures,
    obstructions, and named research boundaries.
```

A theorem root may be theoremically valid while its selected inhabitant remains
axiom-backed. The status field and dependency list must therefore be read
alongside the declaration name.

## Prepared audit surfaces

### Cross-number-theory and MasterPackage audit

```text
package: sieg-und-heil
target: +MasterPackage.ATierableGlobalAudit:leanArts
source: ../sieg-und-heil/MasterPackage/ATierableGlobalAudit.lean
```

This source prints dependencies for the canonical and extended Langlands roots,
forward and full Universal–Grand–Dedekind closures, the two-WX MasterPackage
capstones, fixed-anchor and Weil TPC admissions, and Goldbach finite-identity
receivers.

### MMSM and QUANTUM_EXCLUSION audit

```text
package: B-Tier-Lean-Tree-Mirror
target: +BTierLeanTreeMirror.ATierableGlobalAudit:leanArts
source: ../B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/ATierableGlobalAudit.lean
```

This source prints dependencies for zero-defect equivalences, ordered
certificate exhaustion, finite-observation receivers, the exact physical-to-
selected bridge, and all-cell MMSM assembly.

### Grand-RH native analytic audit

```text
package: langlands-assembly
target: +LanglandsAssembly.GrandRHArithmeticSkeletonAudit:leanArts
source: ../langlands-assembly/LanglandsAssembly/GrandRHArithmeticSkeletonAudit.lean
```

This existing audit surface covers prime-Laguerre arithmetic closure, weighted
L1/L2 and Toeplitz identities, circle density, AAUR, Taylor/continuation,
completed equivalences, and the normalization obstruction. Historical work
passes apply only to their exact older source revisions.

### PLSI master target

```text
package: langlands-assembly
target: +LanglandsAssembly.PLSIAxiomaticMaster:leanArts
source: ../langlands-assembly/LanglandsAssembly/PLSIAxiomaticMaster.lean
```

This target exposes global and local PLSI conservation, Cayley/QQRH, HVR-Satake,
AHVRPNT exhaustion, finite prime-Laguerre, and selected
Dedekind–Universal–Grand–PLSI interfaces.

No current worker or immutable compiler request is assigned to these four
current-main targets. Publishing or indexing them is source preparation only.

## Logical layers

### Canonical AX layer

`LanglandsAssembly.ATierableAxiomEndpoints.AxiomEndpointBatch` contains ten
fields: QQRH, two HVR endpoints, principal AHVR, principal AHVRPNT, H_XY,
Riemann-side Cayley closure, structural Cayley identities, Dirichlet-GRH
identities, and one selected Dedekind-RH package.

It intentionally excludes `GRAND_RH_PLUS`, Universal RH, sharp AHVRPNT, and the
named arithmetic Challengers.

### Extended bridge layer

The repository separately contains visible bridge and target-backed axioms for:

```text
selected Grand RH-plus,
Grand RH-plus -> literal RH,
principal object compatibility,
Dedekind <-> Grand Cayley transport,
Universal <-> Grand Cayley transport,
forward Dedekind -> Grand -> Universal construction,
optional reverse subfamily embeddings.
```

These are catalogued in `UNIVERSAL_GRAND_DEDEKIND_AXIOMS.md`. They are not
silently promoted into the canonical AX layer.

### Federated local layers

TPC fixed-anchor axioms, TPC Weil-shifted axioms, the Goldbach parity-energy
identity, and the Yang–Mills lateral NSE obstruction remain package-local.
Their consequences do not become central project inputs merely because they
are available elsewhere in the monorepository.

## Evidence stages

```text
source declaration or register
  -> assigned native work pass
  -> final certification
  -> database admission
  -> authorized publication.
```

The stages are noninterchangeable. An equivalence theorem, source commit,
compiler exit zero, `Nonempty` wrapper, audit module, or machine-readable
register does not inhabit an open mathematical node or promote evidence.

No Lean, Lake, local kernel audit, hashing, or worker submission was performed
for these register and audit-source files.
