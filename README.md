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
4. [Current sampled-Herglotz MasterPackage frontier V13](A_TIER/MASTERPACKAGE_CURRENT_FRONTIER_V13.md)
5. [V12 six-sector predecessor](A_TIER/MASTERPACKAGE_MINIMAL_AX_FRONTIER_V12.md)
6. [Machine-readable axiom and identity atlas](A_TIER/A_TIERABLE_AXIOM_IDENTITY_ATLAS.json)
7. [Initial strong theorem-root index](A_TIER/STRONG_IDENTITY_ROOTS.json)
8. [Extended theorem roots V2](A_TIER/EXTENDED_IDENTITY_ROOTS_V2.json)
9. [V12 MasterPackage delta](A_TIER/EXTENDED_IDENTITY_ROOTS_V3.json)
10. [Current V13 MasterPackage delta](A_TIER/EXTENDED_IDENTITY_ROOTS_V4.json)
11. [Universal–Grand–Dedekind axiom addendum](A_TIER/UNIVERSAL_GRAND_DEDEKIND_AXIOMS.md)
12. [Grand-RH and PLSI analytic identity atlas](A_TIER/GRAND_RH_PLSI_IDENTITIES.md)
13. [NSE, QFB, and computability identity atlas](A_TIER/NSE_QFB_COMPUTABILITY_IDENTITIES.md)
14. [Arithmetic and certificate identity atlas](A_TIER/ARITHMETIC_COMPUTATIONAL_IDENTITIES.md)
15. [Yang–Mills transfer identity atlas](A_TIER/YANG_MILLS_TRANSFER_IDENTITIES.md)
16. [Axiom-elimination roadmap](A_TIER/AXIOM_ELIMINATION_ROADMAP.md)
17. [Dependency graphs](A_TIER/DEPENDENCY_GRAPH.md)
18. [Prepared audit-target manifest](A_TIER/GLOBAL_AUDIT_TARGETS.json)
19. [Package README](B-Tier-Lean-Tree-Mirror/README.md)
20. [Mathematical specification](docs/QUANTUM_EXCLUSION.md)
21. [QUANTUM_EXCLUSION endpoints](endpoints/QUANTUM_EXCLUSION.md) and [machine register](endpoints/QUANTUM_EXCLUSION.json)
22. [MMSM endpoints](endpoints/MMSM_ENDPOINTS.md) and [machine register](endpoints/MMSM_ENDPOINTS.json)

## Current MasterPackage dependency surface

The canonical ten-field AX batch remains a project-wide registry. It is not the
minimal carrier of the current MasterPackage capstone.

The sharp V13 core is:

```text
arbitrary structural-Cayley carrier
+ six concrete sector obligations
+ AHVR/GP pointwise equivalence
+ GP/HVR exact coordinate identification
+ BKQR/Herglotz exact marked-coordinate sampling
+ one-way BKQR -> Herglotz analytic reconstruction
--------------------------------------------------
minimal five-formulation MASTER_PACKAGE
+ all six Challengers.
```

The registered V13 wrapper fixes only the structural Cayley endpoint. Principal
AHVRPNT and HVR Bernstein are optional routes for constructing the one-point
and twin sector fields; they are not capstone dependencies.

The final representation rib is no longer one opaque `iff` input. Exact
sampling identifies the two BKQR towers with real parts of the Herglotz profile
at disjoint integer coordinates. Herglotz-to-BKQR then follows theoremically by
evaluation and continuity of real parts. Only the reverse analytic direction

```text
BKQR -> Herglotz
```

remains a global reconstruction provider.

Named roots:

```lean
MasterPackage.PublicFrontdoorV13
  .MASTER_PACKAGE_SAMPLED_HERGLOTZ_PUBLIC_CONDITIONAL_CLOSURE_V13

MasterPackage.PublicFrontdoorV13
  .REGISTERED_MASTER_PACKAGE_SAMPLED_HERGLOTZ_PUBLIC_CONDITIONAL_CLOSURE_V13

MasterPackage.BKQRHerglotzSamplingRib
  .HERGLOTZ_AT_TO_BKQR_AT_OF_SAMPLING

MasterPackage.FrontierV5.MASTER_FRONTIER_V5_CLOSES_V13.
```

V12 remains the valid six-sector and AX-carrier reduction beneath V13. V13
refines only the final BKQR/Herglotz representation edge.

## Identity-register architecture

The registers separate:

```text
visible project axioms and external theorem stubs;
conditional equivalence theorems;
axiom-backed selected consequences;
open WX/native/provider closures;
negative obstructions to proposed shortcuts;
historical source-bound work passes;
named B-Tier research boundaries.
```

The theorem-root indexes record exact declarations, source paths, load-bearing
inputs, and limitations. A theorem can be correct as a conditional identity
while its currently selected inhabitant remains axiom-backed.

The number-theory and spectral registers cover:

```text
RH/QQRH/H_XY/Cayley;
Dirichlet-GRH and Dedekind/Grand/Universal chains;
Poisson–Lelong and global/local PLSI;
prime-Laguerre, weighted L1/L2, Toeplitz, circle moments, and AAUR;
Twin-prime, Hardy–Littlewood, Goldbach, prime-root, Collatz, and odd-zeta lanes.
```

The PDE/computability register covers:

```text
periodic action ↔ maximal lifetime;
XRegular = ordinary regularity;
QFB single-window action ↔ regularity;
Weak Fourierman same-trajectory continuation;
QFA bottom-up closures and domain transfers;
infinitesimal-QF ↔ positive-time strong evolution;
bounded Turing core and FRONTKNOB totality;
finite-depth transfer extinction;
connections to QUANTUM_EXCLUSION and MMSM.
```

The Yang–Mills register isolates the sole package-local NSE-obstruction axiom,
the abstract GP/Markov conductance implications, and the still-open physical
continuum and GGH packet-transfer obligations. It does not claim a continuum
Yang–Mills construction or settle the mass-gap problem.

## Evidence and audit targets

Prepared or existing dependency surfaces include:

```text
MasterPackage sampled-Herglotz top-down audit V13
+MasterPackage.ATierableGlobalAudit:leanArts
+BTierLeanTreeMirror.ATierableGlobalAudit:leanArts
+LanglandsAssembly.GrandRHArithmeticSkeletonAudit:leanArts
+LanglandsAssembly.PLSIAxiomaticMaster:leanArts
```

Source inclusion and `#print axioms` commands are not native evidence. No
request-bound finished V13 result is claimed. Historical V10 and Frontier V3
requests remain `SUBMITTED / UNKNOWN`; historical Grand-RH, PLSI, prime-root,
and Collatz receipts remain attached only to their exact source commits and
targets.

The existing package entry point imports both root anchors:

```lean
import BTierLeanTreeMirror
```

The [aggregate](B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean) connects the
MMSM modules to regularity, exceptional measure, finite certificates,
observations, infinitesimal-time, computability, continuation, and bridge
modules. [Reduced repository input](endpoints/ROOT_INPUT.md) records the routine
and conditional reads.

## Pointwise B-Tier research architecture

[GGH_TRIPLE_CLOSURE_ARCHITECTURE (B-Tier.txt)](B-Tier.txt) specifies three
separate conjectural routes above the common GGH and QUANTUM_EXCLUSION
foundation: QUANTUM_OBSTRUCTION (disproof), COMPUTATIONAL_CONSTRUCTION
(proof), and theory-relative MATHEMATICAL_UNDECIDABILITY (independence).
It preserves the registered measure-one MMSM goal and distinguishes
conditional receiving theorems from actual closure evidence.

## What remains open

Native providers must identify the action domain with ordinary NSE regularity
where not already supplied, construct the prescribed fixed Gaussian laws,
establish zero defect and a null selected-representation gap, and supply exact
selected-witness soundness for every quantified cell. The finite-observation,
finite-certificate, bounded-core, and transfer-extinction routes are logical
receivers until their native estimates and effective constructions are built.

GGH remains the underlying representation spine:
[GGH source](Spine/GGH.lean), [GGH endpoint](endpoints/GGH_ENDPOINT.txt).
Historical and lateral work remains indexed in
[MAIN_FRONTIER](endpoints/MAIN_FRONTIER.json) and the
[Strong Measureman register](endpoints/STRONG_MEASUREMAN_THEOREMS.md).

## Evidence and execution

These files contain B-Tier definitions, conditional theorems, proof candidates,
and explicit research hypotheses. No source publication or static register
promotes a theorem to a native pass, final certification, database admission,
or compiled theorem binary.

Compilation requires an explicitly assigned native E-backed WSL Leaner worker
under [CI_WORKFLOW.md](CI_WORKFLOW.md) and [ci/workflow.json](ci/workflow.json).
Assistant-local Lean, Lake, kernel audits, and hashing are prohibited. No worker
was assigned or dispatched for this documentation revision.