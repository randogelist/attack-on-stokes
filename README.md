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
16. [NSE zero/smallness/decomposition/2D3C delta](A_TIER/EXTENDED_IDENTITY_ROOTS_V7.json)
17. [Universal–Grand–Dedekind axiom addendum](A_TIER/UNIVERSAL_GRAND_DEDEKIND_AXIOMS.md)
18. [Grand-RH and PLSI identity atlas](A_TIER/GRAND_RH_PLSI_IDENTITIES.md)
19. [NSE, QFB, and computability identity atlas](A_TIER/NSE_QFB_COMPUTABILITY_IDENTITIES.md)
20. [NSE smallness, decomposition, and 2D3C atlas](A_TIER/NSE_SMALLNESS_DECOMPOSITION_IDENTITIES.md)
21. [GGH density, null-frontier, and Ehrenfest atlas](A_TIER/GGH_DENSITY_EHRENFEST_IDENTITIES.md)
22. [Arithmetic and certificate identity atlas](A_TIER/ARITHMETIC_COMPUTATIONAL_IDENTITIES.md)
23. [Universal analytic minFac GP atlas](A_TIER/MINFAC_ANALYTIC_GP_IDENTITIES.md)
24. [Yang–Mills transfer identity atlas](A_TIER/YANG_MILLS_TRANSFER_IDENTITIES.md)
25. [Axiom-elimination roadmap](A_TIER/AXIOM_ELIMINATION_ROADMAP.md)
26. [Current V16 and analytic-minFac dependency graph](A_TIER/CURRENT_DEPENDENCY_GRAPH_V16.md)
27. [Broader historical dependency graphs](A_TIER/DEPENDENCY_GRAPH.md)
28. [Prepared audit-target manifest](A_TIER/GLOBAL_AUDIT_TARGETS.json)
29. [Package README](B-Tier-Lean-Tree-Mirror/README.md)
30. [QUANTUM_EXCLUSION specification](docs/QUANTUM_EXCLUSION.md)
31. [QUANTUM_EXCLUSION endpoints](endpoints/QUANTUM_EXCLUSION.md) and [machine register](endpoints/QUANTUM_EXCLUSION.json)
32. [MMSM endpoints](endpoints/MMSM_ENDPOINTS.md) and [machine register](endpoints/MMSM_ENDPOINTS.json)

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

The current V16/native-Cayley theorem type no longer carries the historical
ten-field batch, the selected structural-Cayley endpoint, an external GP/HVR
identification, or opaque BKQR/Herglotz implications.

`NATIVE_CAYLEY_MINIMAL_AX_INPUTS` uses the constructed native Cayley identity
package. One Hausdorff moment tower definitionally supplies canonical GP and
HVR and theoremically supplies derived BKQR. Exact sampling proves
`Herglotz -> BKQR`; controlled finite truncations prove `BKQR -> Herglotz`.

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

## NSE smallness, decomposition, and exact 2D3C reduction

The PDE register now distinguishes three regularity mechanisms:

```text
critical homogeneous H^(1/2) smallness;
large independent 2D3C base plus small anisotropic remainder;
exact coordinate-invariant L2 reduction to 2D NSE and a passive scalar.
```

The zero datum has an endpoint-independent exact theorem.

For nonzero smooth critical-small data, the B-Tier chain is:

```text
critical energy absorption
-> exponential critical decay
-> finite L4_t L6_x Serrin norm
-> H1 continuation
-> unrestricted Leray-Hopf uniqueness.
```

The current Lean root is still a receiver from `AnalyticEndpoints`; that
structure is not constructed in the package.

`NSE_DECOMP_SMOOTH_SMALL` is recorded at B-Tier under the frozen criterion

```text
sqrt(||partial_j u0||_2 ||grad u0||_2)
* exp(Cd ||Pi_j u0||_2^2 / nu^2)
< c nu.
```

The corrected proof uses an independent global 2D3C base. It does not identify
that base with `Pi_j u(t)`, whose exact projected equation contains a forcing
from the remainder self-interaction. Explicit high-frequency and large-shear
families show that the critical-small and decomposition classes are
incomparable.

The rough target `NSE_NOH.NSE_NOH` remains a proposition defining the desired
root for every divergence-free coordinate-invariant L2 datum. The theorem
`NSE_NOH.from_analytic_ports` closes it only after supplying:

```text
physical invariant L2 split;
global planar L2 NSE;
global passive scalar;
exact three-dimensional reconstruction.
```

Coefficient-level support and energy splitting do not yet establish those
physical ports.

## Universal analytic `minFac` package

The repository contains both a discrete and an analytic exact encoding of
`Nat.minFac N`. For every `N > 1`:

```text
q = Nat.minFac N
  ↔ q is the first active divisor coordinate;

q = Nat.minFac N
  ↔ q is the ground state of the finite nontrivial-divisor spectrum.
```

The exponential divisor kernel is a finite-rank covariance kernel because each
finite evaluation matrix is a Gram matrix. Its diagonal partition function
recovers the least factor through normalized variance, free energy, Gibbs mean,
and logarithmic slope. This is a universal spectral/thermodynamic
representation, not a faster factorization algorithm or a numerical value.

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

M6 separates smooth ambient reference-path density, smooth tangent density,
relative smooth density inside the admitted manifold, and finite-dimensional
nullity of the accessible radial frontier. Null frontier does not imply empty
frontier or nullity of the entire nonadmitted remainder.

Under small-data admission and openness:

```text
GGH_C ↔ not GGH_O.
```

At an actual finite accessible endpoint, the Ehrenfest/Osgood support package
derives graph-norm escape, degeneration of the selected positive Fourier
observable, and divergent oriented normalized flux. These are necessary
signatures of an obstruction; they do not construct one.

## Strength classification

The A-Tier register distinguishes:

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
finite truncations is a real dependency refinement, but truncation uniformity
remains substantive analytical work. Historical or package-local AX inputs
remain AX-backed after export.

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
+MinFacGPAnalyticWorkCheck:leanArts
```

The analytic minFac target is `NOT_SUBMITTED`. Historical V10, Frontier V3,
Grand-RH, PLSI, prime-root, Collatz, GGH, critical-small, and N02 receipts remain
bound only to their exact source commits and theorem surfaces.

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

For the current MasterPackage lane, the main work is the six actual AHVR
sectors, sectorwise AHVR/canonical-GP identification, exact profile sampling,
and uniform finite-truncation realization.

For the PDE smallness/decomposition lane, current Lean work must construct the
critical `AnalyticEndpoints`, and the rough `NSE_NOH` line must construct the
physical invariant split, planar/passive flows, and exact lift.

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
