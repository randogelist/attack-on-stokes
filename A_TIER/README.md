# A_TIER register

**Branch:** `main`  
**Role:** navigation and source-bound evidence separation  
**Project goal:** unchanged — `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`

This directory separates four different objects that must not be conflated:

1. human-readable A-Tierable axiom and strong-identity registers;
2. machine-readable dependency metadata;
3. exact source-bound certification/publication records;
4. future proof-recovery and axiom-elimination work.

## Files

| File | Role | Evidence boundary |
|---|---|---|
| [`../A-TIERABLE-AXIOMS.md`](../A-TIERABLE-AXIOMS.md) | Central human-readable register for the canonical AX batch, major equivalence atlases, MASTER_PACKAGE, MMSM, QUANTUM_EXCLUSION, and GGH. | Static source register only. |
| [`UNIVERSAL_GRAND_DEDEKIND_AXIOMS.md`](UNIVERSAL_GRAND_DEDEKIND_AXIOMS.md) | Addendum for noncentral target-backed and design-stage axioms, including the selected Universal–Grand–Dedekind six-node chain. | Static dependency register only. |
| [`A_TIERABLE_AXIOM_IDENTITY_ATLAS.json`](A_TIERABLE_AXIOM_IDENTITY_ATLAS.json) | Machine-readable inventory of 27 central and extended visible axioms, 15 identity atlases, local axiom groups, open providers, and anti-circularity rules. | Metadata only; not a kernel audit. |
| [`FRONTDOOR.json`](FRONTDOOR.json) | Existing source-bound FRONTDOOR certification/publication record. | Applies only to its exact theorem, source commit, package, certificate, database admission, and publication binding. It does not certify the registers or any unrelated theorem. |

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
compiler exit zero, `Nonempty` wrapper, or machine-readable register does not
inhabit an open mathematical node or promote evidence.

No Lean, Lake, local kernel audit, hashing, or worker submission was performed
for these register files.