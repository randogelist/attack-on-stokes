# attack-on-stokes

## Main package: MMSM and QUANTUM_EXCLUSION

**Branch:** `main` · **Tier:** B-Tier · **Source status:** prepared, uncompiled.

The main package anchors are **MMSM** and **QUANTUM_EXCLUSION**. The frozen
goal remains `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`: for every finite dimension
`d ≥ 2`, both `T^d` and `R^d`, and every positive viscosity, prove that the
selected global GGH trace image is sound and has probability one under the
prescribed law for that dimension and domain.

| Anchor | What it supplies | Main source endpoint |
|---|---|---|
| `QUANTUM_EXCLUSION` | A finite-horizon regularity domain, its exceptional measure, the zero-defect equivalence, and finite-certificate mass exhaustion. | `BTierLeanTreeMirror.QUANTUM_EXCLUSION.QUANTUM_EXCLUSION` |
| `MMSM` | Sound, measurable selected global admission with full mass in every registered cell. | `BTierLeanTreeMirror.MMSM.MMSM_of_routes` |
| Their connection | Physical zero defect plus a null selected-representation gap yields MMSM; a sound measurable MMSM frontier implies both nullities. | `BTierLeanTreeMirror.MMSM.MMSM_iff_quantum_exclusion_and_null_gap` |

The law is fixed before viscosity, horizon, or certificate budget varies.
`QUANTUM_EXCLUSION` characterizes the zero-defect condition; it does not
supply the missing fixed-Gaussian probability estimate. The PDE criterion,
native GGH soundness, and representation-gap estimate remain explicit inputs.

## Read and import

Start with:

1. [Project goal](PROJECT_GOAL.txt)
2. [A-Tierable axiom and strong-identity register](A-TIERABLE-AXIOMS.md)
3. [A-Tier navigation and evidence boundaries](A_TIER/README.md)
4. [Machine-readable axiom and identity atlas](A_TIER/A_TIERABLE_AXIOM_IDENTITY_ATLAS.json)
5. [Machine-readable strong theorem-root index](A_TIER/STRONG_IDENTITY_ROOTS.json)
6. [Universal–Grand–Dedekind axiom addendum](A_TIER/UNIVERSAL_GRAND_DEDEKIND_AXIOMS.md)
7. [Grand-RH and PLSI analytic identity atlas](A_TIER/GRAND_RH_PLSI_IDENTITIES.md)
8. [Axiom-elimination roadmap](A_TIER/AXIOM_ELIMINATION_ROADMAP.md)
9. [Dependency graphs](A_TIER/DEPENDENCY_GRAPH.md)
10. [Prepared audit-target manifest](A_TIER/GLOBAL_AUDIT_TARGETS.json)
11. [Package README](B-Tier-Lean-Tree-Mirror/README.md)
12. [Mathematical specification](docs/QUANTUM_EXCLUSION.md)
13. [QUANTUM_EXCLUSION endpoints](endpoints/QUANTUM_EXCLUSION.md) and [machine register](endpoints/QUANTUM_EXCLUSION.json)
14. [MMSM endpoints](endpoints/MMSM_ENDPOINTS.md) and [machine register](endpoints/MMSM_ENDPOINTS.json)

The A-Tierable registers separate the canonical ten-field AX batch from
noncentral target-backed and design-stage bridge axioms. In particular, they
record the exact selected Universal–Grand–Dedekind six-node chain and prevent
its strong axiom-dependent consequences from being mistaken for unconditional
proofs.

The strong-root index names exact declarations and records whether each entry is
an axiom atlas, a theoremic conditional identity, an axiom-backed consequence,
an open-work receiver, a negative obstruction, or a named research boundary.
It also records the source path, load-bearing inputs, and the limitation that
must survive downstream reuse.

The Grand-RH/PLSI addendum expands the Poisson–Lelong, PLSI, prime-Laguerre,
weighted Fourier, circle-moment, AAUR, Taylor, and completed-zero equivalence
layers. It also records the normalization obstruction preventing a raw universal
identification of the prime-Laguerre coefficients with probability-normalized
HVR moments.

The elimination roadmap orders finite proof recovery, frozen-source
reconnection, object identification, cross-family Cayley bridges, the two
MASTER_PACKAGE work inputs, MMSM native providers, and native GGH graph
inversion. The dependency graphs show which arrows are theoremic and which
remain AX, WX, or native-provider inputs.

Four focused dependency targets are registered as prepared current-main source:

```text
+MasterPackage.ATierableGlobalAudit:leanArts
+BTierLeanTreeMirror.ATierableGlobalAudit:leanArts
+LanglandsAssembly.GrandRHArithmeticSkeletonAudit:leanArts
+LanglandsAssembly.PLSIAxiomaticMaster:leanArts
```

No current worker is assigned and no immutable compiler request has been
created for these targets. Historical receipts for older Grand-RH/PLSI sources
remain bound to their exact revisions.

The existing package entry point imports both anchors:

```lean
import BTierLeanTreeMirror
```

The [aggregate](B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean) connects the
existing MMSM modules to the new regularity, measure, certificate, and bridge
modules. [Reduced repository input](endpoints/ROOT_INPUT.md) records the
routine and conditional reads.

## Pointwise B-Tier research architecture

[GGH_TRIPLE_CLOSURE_ARCHITECTURE (B-Tier.txt)](B-Tier.txt) specifies three
separate conjectural routes above the common GGH and QUANTUM_EXCLUSION
foundation: QUANTUM_OBSTRUCTION (disproof), COMPUTATIONAL_CONSTRUCTION
(proof), and theory-relative MATHEMATICAL_UNDECIDABILITY (independence).
It preserves the registered measure-one MMSM goal and distinguishes
conditional receiving theorems from actual closure evidence.

## What remains open

Native providers must identify the action domain with ordinary NSE regularity,
construct the prescribed fixed Gaussian laws, establish zero defect and a null
selected-representation gap, and supply exact selected-witness soundness for
every quantified cell. The Gaussian finite-observation route is specified at
paper level; no numerical probability integrator or effective certificate
enumerator is implemented here.

GGH remains the underlying representation spine:
[GGH source](Spine/GGH.lean), [GGH endpoint](endpoints/GGH_ENDPOINT.txt).
Historical and lateral work remains indexed in
[MAIN_FRONTIER](endpoints/MAIN_FRONTIER.json) and the
[Strong Measureman register](endpoints/STRONG_MEASUREMAN_THEOREMS.md).

## Evidence and execution

These files contain B-Tier definitions and proof candidates with explicit
hypotheses. No current-source Lean work pass, final certification, database
admission, or compiled theorem binary is claimed. Historical receipts apply
only to their exact historical sources.

Compilation requires an explicitly assigned native E-backed WSL Leaner
worker under [CI_WORKFLOW.md](CI_WORKFLOW.md) and
[ci/workflow.json](ci/workflow.json). Assistant-local Lean, Lake, kernel audits,
and hashing are prohibited. No worker was assigned or dispatched for this
source-development revision.
