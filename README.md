# attack-on-stokes

## Main package: MMSM and QUANTUM_EXCLUSION

**Branch:** `main` · **Tier:** B-Tier · **Source status:** prepared; evidence is
source-bound per target.

The main package anchors are **MMSM** and **QUANTUM_EXCLUSION**. The frozen
goal remains `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`: for every finite dimension
`d ≥ 2`, both `T^d` and `R^d`, and every positive viscosity, prove that the
selected global GGH trace image is sound and has probability one under the
prescribed law for that dimension and domain.

| Anchor | What it supplies | Main source endpoint |
|---|---|---|
| `QUANTUM_EXCLUSION` | Finite-horizon regularity domain, exceptional measure, zero-defect equivalence, and finite-certificate mass exhaustion. | `BTierLeanTreeMirror.QUANTUM_EXCLUSION.QUANTUM_EXCLUSION` |
| `MMSM` | Sound, measurable selected global admission with full mass in every registered cell. | `BTierLeanTreeMirror.MMSM.MMSM_of_routes` |
| Their connection | Physical zero defect plus a null selected-representation gap yields MMSM; a sound measurable MMSM frontier implies both nullities. | `BTierLeanTreeMirror.MMSM.MMSM_iff_quantum_exclusion_and_null_gap` |

The law is fixed before viscosity, horizon, or certificate budget varies.
`QUANTUM_EXCLUSION` characterizes the zero-defect condition; it does not supply
the fixed-Gaussian probability estimate. The PDE criterion, native GGH
soundness, and representation-gap estimate remain explicit inputs.

## Read and import

Start with:

1. [Project goal](PROJECT_GOAL.txt)
2. [Historical A-Tierable axiom and strong-identity register](A-TIERABLE-AXIOMS.md)
3. [Current A-Tier navigation and evidence boundaries](A_TIER/README.md)
4. [Compact current identity index](A_TIER/CURRENT_IDENTITY_INDEX.json)
5. [Axiom/identity strength matrix](A_TIER/AXIOM_IDENTITY_STRENGTH_MATRIX.md)
6. [Current uniform-truncation MasterPackage frontier V16](A_TIER/MASTERPACKAGE_CURRENT_FRONTIER_V16.md)
7. [V13 sampling-stage predecessor](A_TIER/MASTERPACKAGE_CURRENT_FRONTIER_V13.md)
8. [V12 six-sector predecessor](A_TIER/MASTERPACKAGE_MINIMAL_AX_FRONTIER_V12.md)
9. [Machine-readable axiom and identity atlas](A_TIER/A_TIERABLE_AXIOM_IDENTITY_ATLAS.json)
10. [Initial strong theorem-root index](A_TIER/STRONG_IDENTITY_ROOTS.json)
11. [Extended theorem roots V2](A_TIER/EXTENDED_IDENTITY_ROOTS_V2.json)
12. [V12 MasterPackage delta](A_TIER/EXTENDED_IDENTITY_ROOTS_V3.json)
13. [V13 sampled-Herglotz delta](A_TIER/EXTENDED_IDENTITY_ROOTS_V4.json)
14. [GGH density/action/Ehrenfest delta](A_TIER/EXTENDED_IDENTITY_ROOTS_V5.json)
15. [Current V16 and analytic-minFac delta](A_TIER/EXTENDED_IDENTITY_ROOTS_V6.json)
16. [Universal–Grand–Dedekind axiom addendum](A_TIER/UNIVERSAL_GRAND_DEDEKIND_AXIOMS.md)
17. [Grand-RH and PLSI identity atlas](A_TIER/GRAND_RH_PLSI_IDENTITIES.md)
18. [NSE, QFB, and computability identity atlas](A_TIER/NSE_QFB_COMPUTABILITY_IDENTITIES.md)
19. [GGH density, null-frontier, and Ehrenfest atlas](A_TIER/GGH_DENSITY_EHRENFEST_IDENTITIES.md)
20. [Arithmetic and certificate identity atlas](A_TIER/ARITHMETIC_COMPUTATIONAL_IDENTITIES.md)
21. [Universal analytic minFac GP atlas](A_TIER/MINFAC_ANALYTIC_GP_IDENTITIES.md)
22. [Yang–Mills transfer identity atlas](A_TIER/YANG_MILLS_TRANSFER_IDENTITIES.md)
23. [Axiom-elimination roadmap](A_TIER/AXIOM_ELIMINATION_ROADMAP.md)
24. [Current V16 and analytic-minFac dependency graph](A_TIER/CURRENT_DEPENDENCY_GRAPH_V16.md)
25. [Broader historical dependency graphs](A_TIER/DEPENDENCY_GRAPH.md)
26. [Prepared audit-target manifest](A_TIER/GLOBAL_AUDIT_TARGETS.json)
27. [Package README](B-Tier-Lean-Tree-Mirror/README.md)
28. [QUANTUM_EXCLUSION specification](docs/QUANTUM_EXCLUSION.md)
29. [QUANTUM_EXCLUSION endpoints](endpoints/QUANTUM_EXCLUSION.md) and [machine register](endpoints/QUANTUM_EXCLUSION.json)
30. [MMSM endpoints](endpoints/MMSM_ENDPOINTS.md) and [machine register](endpoints/MMSM_ENDPOINTS.json)

## Current MasterPackage dependency surface

The canonical ten-field AX batch remains a project-wide registry. It is not the
fixed carrier of the current native-Cayley capstone.

The sharp V16 source boundary is:

```text
native Cayley identity package
+ six concrete AHVR sector obligations
+ AHVR ↔ canonical GP in every sector
+ exact BKQR/Herglotz marked-coordinate sampling
+ finite BKQR-coordinate representation for every truncation
+ profile approximation uniform in the cutoff variable
+ target-truncation convergence
--------------------------------------------------------
canonical GP ↔ HVR ↔ derived BKQR ↔ Herglotz
+ minimal five-formulation MASTER_PACKAGE
+ Universal RH
+ sharp AHVRPNT
+ Dickson
+ Hardy–Littlewood
+ Twin Primes
+ Strong Goldbach.
```

### Dependencies eliminated from the current wrapper

The current V16/native-Cayley theorem type no longer carries:

```text
the historical ten-field AxiomEndpointBatch;
the selected structural-Cayley research endpoint;
an external GP/HVR coordinate-identification argument;
an opaque Herglotz-to-BKQR implication;
an opaque BKQRToHerglotzReconstruction provider.
```

`NATIVE_CAYLEY_MINIMAL_AX_INPUTS` uses the constructed native Cayley identity
package. One Hausdorff moment tower definitionally supplies canonical GP and
HVR and theoremically supplies derived BKQR.

Exact sampling proves `Herglotz -> BKQR`. The remaining reverse direction is no
longer an opaque field: finite-coordinate reconstruction plus uniform profile
tails and target convergence prove `BKQR -> Herglotz`.

The current frontier therefore has four explicit groups:

```text
1. six AHVR sectors;
2. AHVR ↔ canonical GP sectorwise;
3. exact marked-coordinate sampling;
4. controlled finite truncation representation.
```

Principal AHVRPNT and HVR Bernstein remain optional methods for constructing
the one-point and twin sectors, not dependencies of the capstone.

### Current roots

```lean
MasterPackage.PublicFrontdoorV16
  .MASTER_PACKAGE_TRUNCATION_PUBLIC_CONDITIONAL_CLOSURE_V16

MasterPackage.PublicFrontdoorV16
  .NATIVE_CAYLEY_MASTER_PACKAGE_TRUNCATION_PUBLIC_CONDITIONAL_CLOSURE_V16

MasterPackage.FrontierV8
  .NATIVE_CAYLEY_MASTER_FRONTIER_V8_CLOSES_V16

MasterPackage.TruncatedBKQRHerglotzRib
  .BKQR_AT_TO_HERGLOTZ_AT_OF_TRUNCATION_REPRESENTATION

MasterPackage.TruncatedBKQRHerglotzRib
  .BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_TRUNCATION_REPRESENTATION.
```

## Universal analytic `minFac` package

The repository now contains both a discrete and an analytic exact encoding of
`Nat.minFac N`.

For every `N > 1`:

```text
q = Nat.minFac N
  ↔ q is the first active divisor coordinate;

q = Nat.minFac N
  ↔ q is the ground state of the finite nontrivial-divisor spectrum.
```

The exponential divisor kernel is a finite-rank covariance kernel because each
finite evaluation matrix is a Gram matrix. Its diagonal partition function
recovers the least factor through:

```text
normalized ground-state mass -> 1;
free energy -> Nat.minFac N;
Gibbs mean -> Nat.minFac N;
-1/2 logarithmic slope = Gibbs mean at every finite parameter.
```

The consolidated source theorem supplies all analytical faces simultaneously.
This is a universal spectral/thermodynamic representation, not a faster
factorization algorithm, a record-prime calculation, or a numerical value.

## GGH structural and terminal identities

The GGH architecture distinguishes:

```text
Qrep_T ≃ D_T
  exact representation of the already admitted smooth domain;

GGH_C : D_T = S
  universal exact admission, open;

GGH_O : F_acc is nonempty
  actual accessible obstruction, open.
```

The total fallback map `S -> Qrep_T` is surjective but has exact readout only on
`D_T`; it is not universal regularity.

M6 separates:

```text
smooth ambient reference-path density;
smooth tangent density in the closed Hilbert tangent fibre;
relative smooth density inside the admitted critical manifold;
finite-dimensional nullity of the accessible radial frontier.
```

The null-frontier theorem does not show the frontier empty and does not show the
entire nonadmitted remainder null.

Under small-data admission and openness:

```text
GGH_C ↔ not GGH_O.
```

At an actual finite accessible endpoint, the Ehrenfest/Osgood support package
derives graph-norm escape, degeneration of the selected positive Fourier
observable, and divergent oriented normalized flux. These are necessary
signatures of an obstruction; they do not construct one.

## Strength classification

The A-Tier register now distinguishes:

```text
DEF       definitional/canonical identity;
EXACT     finite or pointwise exact theorem;
LIMIT     analytic passage from explicit uniformity/convergence inputs;
EQUIV     conditional equivalence theorem;
RECEIVER  major closure from named work packages;
AX        visible selected research axiom;
TARGET    target-strength frontier or conjectural provider;
EVIDENCE  operational source/work/certification state.
```

An `iff` theorem does not prove either side. Replacing an opaque implication by
finite truncations is a real dependency refinement, but the truncation
uniformity remains substantive analytical work. Historical or package-local AX
inputs remain AX-backed after export.

## Evidence and audit targets

The current MasterPackage request is:

```text
request: master-current-v16-c163131e-e02-r1
worker: leaner-e-02
target: +MasterPackage.CurrentTopDownAuditV16:leanArts
source: c163131ef1cb6621578e6b57dc4d9b33192631c7
state: SUBMITTED
terminal_result: UNKNOWN.
```

This documentation update does not query status, restart the job, or promote
evidence.

Other prepared or existing surfaces include:

```text
+MasterPackage.ATierableGlobalAudit:leanArts
+BTierLeanTreeMirror.ATierableGlobalAudit:leanArts
+LanglandsAssembly.GrandRHArithmeticSkeletonAudit:leanArts
+LanglandsAssembly.PLSIAxiomaticMaster:leanArts

MinFacGPWorkCheck.lean
MinFacGPKernelWorkCheck.lean
MinFacGPGibbsWorkCheck.lean
MinFacGPAnalyticWorkCheck.lean
```

The analytic minFac sources have no assigned native worker. Historical V10,
Frontier V3, Grand-RH, PLSI, prime-root, Collatz, and GGH receipts remain bound
only to their exact source commits and targets.

The existing package entry point imports both root anchors:

```lean
import BTierLeanTreeMirror
```

The [aggregate](B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean) connects MMSM
to regularity, exceptional measure, certificates, observations,
infinitesimal-time, computability, continuation, and bridge modules.

## Pointwise B-Tier research architecture

[GGH_TRIPLE_CLOSURE_ARCHITECTURE (B-Tier.txt)](B-Tier.txt) specifies three
separate conjectural routes above the common GGH and QUANTUM_EXCLUSION
foundation: QUANTUM_OBSTRUCTION, COMPUTATIONAL_CONSTRUCTION, and
MATHEMATICAL_UNDECIDABILITY. It preserves the measure-one MMSM goal and keeps
conditional receiving theorems separate from closure evidence.

## What remains open

For the current MasterPackage lane, the main work is now the six actual AHVR
sectors, sectorwise AHVR/canonical-GP identification, exact profile sampling,
and uniform finite-truncation realization.

For MMSM/GGH, native providers must construct the fixed Gaussian laws, establish
zero defect and a null selected-representation gap, and supply exact selected
witness soundness for every cell. Computational routes still require effective
codings and recursive constructions rather than abstract Boolean functions.

GGH remains the underlying representation spine:
[GGH source](Spine/GGH.lean), [GGH endpoint](endpoints/GGH_ENDPOINT.txt).
Historical and lateral work remains indexed in
[MAIN_FRONTIER](endpoints/MAIN_FRONTIER.json) and the
[Strong Measureman register](endpoints/STRONG_MEASUREMAN_THEOREMS.md).

## Evidence and execution

These files contain definitions, conditional theorems, proof candidates, and
explicit research hypotheses. Source publication or a static register does not
establish a native work pass, final certification, database admission, or a
compiled theorem binary.

Compilation requires an explicitly assigned native E-backed WSL Leaner worker
under [CI_WORKFLOW.md](CI_WORKFLOW.md) and [ci/workflow.json](ci/workflow.json).
Assistant-local Lean, Lake, kernel audits, and hashing are prohibited. No new
worker was assigned or dispatched for this documentation revision.
