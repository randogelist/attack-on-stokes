# attack-on-stokes

## Main package: MMSM and QUANTUM_EXCLUSION

**Branch:** `main` · **Tier:** B-Tier · **Source status:** prepared; evidence is
source-bound per exact theorem target.

The main package anchors are **MMSM** and **QUANTUM_EXCLUSION**. The frozen
goal remains `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`: for every finite dimension
`d ≥ 2`, both `T^d` and `R^d`, and every positive viscosity, prove that the
selected global GGH trace image is sound and has probability one under the
prescribed law for that dimension and domain.

| Anchor | What it supplies | Main endpoint |
|---|---|---|
| `QUANTUM_EXCLUSION` | Finite-horizon regularity domain, exceptional measure, zero-defect equivalence, and finite-certificate mass exhaustion. | `BTierLeanTreeMirror.QUANTUM_EXCLUSION.QUANTUM_EXCLUSION` |
| `MMSM` | Sound, measurable selected global admission with full mass in every registered cell. | `BTierLeanTreeMirror.MMSM.MMSM_of_routes` |
| Their connection | Physical zero defect plus a null selected-representation gap yields MMSM; a sound measurable MMSM frontier implies both nullities. | `BTierLeanTreeMirror.MMSM.MMSM_iff_quantum_exclusion_and_null_gap` |

The law is fixed before viscosity, horizon, or certificate budget varies.
`QUANTUM_EXCLUSION` characterizes the zero-defect condition; it does not supply
the fixed-Gaussian probability estimate. Native PDE identification, selected
GGH soundness, and representation-gap nullity remain explicit inputs.

## Current A-Tierable registers

Start with:

1. [Project goal](PROJECT_GOAL.txt)
2. [Historical A-Tierable axiom register](A-TIERABLE-AXIOMS.md)
3. [Current A-Tier navigation](A_TIER/README.md)
4. [Compact current identity index](A_TIER/CURRENT_IDENTITY_INDEX.json)
5. [Axiom/identity strength matrix](A_TIER/AXIOM_IDENTITY_STRENGTH_MATRIX.md)
6. [Current MasterPackage V16 frontier](A_TIER/MASTERPACKAGE_CURRENT_FRONTIER_V16.md)
7. [V16 dependency graph](A_TIER/CURRENT_DEPENDENCY_GRAPH_V16.md)
8. [V16/native-Cayley and analytic-minFac roots](A_TIER/EXTENDED_IDENTITY_ROOTS_V6.json)
9. [NSE zero/smallness/decomposition/2D3C roots](A_TIER/EXTENDED_IDENTITY_ROOTS_V7.json)
10. [Strong Measureman fixed-law roots](A_TIER/EXTENDED_IDENTITY_ROOTS_V8.json)
11. [Dimension/domain all-cell assembly roots](A_TIER/EXTENDED_IDENTITY_ROOTS_V9.json)
12. [Universal factor-extrema roots](A_TIER/EXTENDED_IDENTITY_ROOTS_V10.json)
13. [Priority Fourier geometry and finite-budget roots](A_TIER/EXTENDED_IDENTITY_ROOTS_V11.json)
14. [QNSED and whole-space QFA closure roots](A_TIER/EXTENDED_IDENTITY_ROOTS_V12.json)
15. [Fourierman analytic primitive roots](A_TIER/EXTENDED_IDENTITY_ROOTS_V13.json)
16. [Grand-RH and PLSI atlas](A_TIER/GRAND_RH_PLSI_IDENTITIES.md)
17. [NSE, QFB, and computability atlas](A_TIER/NSE_QFB_COMPUTABILITY_IDENTITIES.md)
18. [NSE smallness and decomposition atlas](A_TIER/NSE_SMALLNESS_DECOMPOSITION_IDENTITIES.md)
19. [Priority Fourier geometry atlas](A_TIER/PRIORITY_FOURIER_GEOMETRY_IDENTITIES.md)
20. [Fourierman analytic primitive atlas](A_TIER/FOURIERMAN_ANALYTIC_PRIMITIVES_IDENTITIES.md)
21. [QNSED and physical QFA closure atlas](A_TIER/QNSED_QFA_CLOSURE_IDENTITIES.md)
22. [Strong Measureman fixed-law atlas](A_TIER/STRONG_MEASUREMAN_FIXED_LAW_IDENTITIES.md)
23. [Dimension/domain assembly atlas](A_TIER/DIMENSION_DOMAIN_ASSEMBLY_IDENTITIES.md)
24. [GGH density and Ehrenfest atlas](A_TIER/GGH_DENSITY_EHRENFEST_IDENTITIES.md)
25. [Arithmetic and certificate atlas](A_TIER/ARITHMETIC_COMPUTATIONAL_IDENTITIES.md)
26. [Analytic minFac GP atlas](A_TIER/MINFAC_ANALYTIC_GP_IDENTITIES.md)
27. [Factor-extrema and divisor-duality atlas](A_TIER/FACTOR_EXTREMA_DUALITY_IDENTITIES.md)
28. [Yang–Mills transfer atlas](A_TIER/YANG_MILLS_TRANSFER_IDENTITIES.md)
29. [Audit-target manifest](A_TIER/GLOBAL_AUDIT_TARGETS.json)
30. [Package README](B-Tier-Lean-Tree-Mirror/README.md)
31. [QUANTUM_EXCLUSION specification](docs/QUANTUM_EXCLUSION.md)
32. [MMSM endpoint register](endpoints/MMSM_ENDPOINTS.md)

## Current MasterPackage dependency surface

The historical ten-field AX batch remains a project-wide registry. It is not
the fixed carrier of the current native-Cayley capstone.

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

The current theorem type no longer carries:

```text
the historical ten-field batch;
the selected structural-Cayley research endpoint;
an external GP/HVR identification;
an opaque Herglotz-to-BKQR implication;
an opaque BKQRToHerglotzReconstruction provider.
```

One Hausdorff moment tower supplies canonical GP, HVR, and derived BKQR.
Exact marked-coordinate sampling proves `Herglotz → BKQR`. Controlled finite
truncations prove `BKQR → Herglotz` through one explicit uniform passage.

The remaining frontier is concentrated in four groups:

```text
six AHVR sectors;
AHVR ↔ canonical GP sectorwise;
exact marked-coordinate sampling;
finite truncation representation with uniform tails and target convergence.
```

The current request is registered as:

```text
request: master-current-v16-c163131e-e02-r1
worker: leaner-e-02
target: +MasterPackage.CurrentTopDownAuditV16:leanArts
state: SUBMITTED
terminal_result: UNKNOWN.
```

No status polling or evidence promotion is performed by this documentation.

## Direct all-cell MMSM assembly

The final cell index is:

```text
finite dimension d ≥ 2
× {torus, whole space}
× positive viscosity.
```

At one cell, `FrontierAt` means:

```text
measurable selected admission;
native exact-readout soundness;
full selected mass under one prescribed fixed law.
```

`MMSM_of_routes` receives one complete provider packet in every cell:

```text
NativeSpine
+ admitted-event measurability
+ one CoverageRoute
---------------------------
MMSM in all cells.
```

The route may be window-based or action-based and may vary with dimension,
domain, and viscosity. Prefix-tightness and capped-burst theorems are bridges
into the action route, not proofs of their analytical premises.

Direct all-cell assembly does **not** require a torus/whole-space equivalence.
The ordinary three-dimensional NSE equivalence remains conditional on two
directed obstruction transfers. The stronger fixed-law target
`T3_STRONG_MEASUREMAN_IFF_R3_STRONG_MEASUREMAN` must also preserve laws,
actions, readouts, selected soundness, full mass, and null gaps; it remains
open and optional for the direct capstone.

## Strong Measureman identities and open provider

The exact generic source includes:

```text
countable conull conjunctions;
canonical equal-readout window quotients and restrictions;
global witness iff all or any cofinal family of windows;
global trace image = intersection of finite-window images;
global regular-to-selected gap = union of finite-window gaps;
finite-budget failure decomposition;
almost-sure admission iff finite-section mass exhaustion;
null infinite budget iff one cofinal cutoff subsequence is tight;
open exact-readout atlas events and positive mass;
uniform small-data admission on every finite T³ window;
unique gluing of compatible L² forces and inverse responses on the half-line.
```

The exact failure decomposition is:

```text
mass(admitted complement)
  = mass(infinite budget)
    + mass(finite budget but not admitted).
```

The live T³ provider is `T3_PREFIX_TIGHTNESS`: one fixed finite threshold must
control projected-horizon action in probability at arbitrarily late cutoffs.
Consequently T³ Strong Measureman, R³ Strong Measureman, and their fixed-law
cross-domain equivalence remain open.

## Priority Fourier geometry and finite-budget continuation

The priority layer records exact all-dimensional Fourier-sector and phase
identities together with the strongest current finite-budget continuation
front.

```text
H1 coordinate-order sectors partition the squared H1 norm on R^d and T^d;
unit Fourier phases preserve every complex-linear polarization power;
odd phases preserve the real periodic subspace;
3D helical powers and mixed helical cross spectra are phase-invariant;
canonical Galerkin enstrophy is eventually bounded on every strictly
preterminal compact interval;
periodic action is finite exactly before, and infinite exactly at or after,
the native maximal lifetime;
finite squared Fourierman time budget supplies a late restart crossing the cap;
matched subwindows consolidate into one same-velocity restart;
uniform endpoint trace, physical time derivative, smooth pressure,
and pointwise NSE hold across the former cap.
```

The Euclidean and periodic pointwise capstones continue the **same supplied
physical velocity** past the cap. Their finite weighted time budget, front,
resolvent, solenoidal, and matching interfaces remain explicit inputs. They do
not prove finite budget for every possible front.

## Fourierman analytic primitive layer

The continuation capstones rest on a now separately indexed exact primitive
package:

```text
canonical finite-axis sorting and unique rank inversion;
measurable coordinate-order sectors with exact Euclidean/periodic H1
Pythagoras and boundary tie handling;
relative-phase and common-phase cross-spectrum formulas;
exact beta-kernel mass pi;
projected heat-convolution bound b^(-1/2);
quarter-power Duhamel bound pi/sqrt(nu);
exact whole-space enstrophy/Fourier normalization;
all-dimensional lattice shell and heat-mass estimates;
continuous positive-lag operator-valued heat kernel;
unique contraction-ball mild path;
restart time nu^3/(128*pi^3*C^2*Q^2);
terminal dyadic lower bound proportional to log 2;
pressure L1 and weighted bounds with conservative splitting;
Hermitian preservation and real Euclidean/torus velocity-pressure readout.
```

This resolves the local analytic construction and complex-to-real reconstruction
seams for a selected slice. It does not prove that the temporal Fourierman
budget is finite for every physical front, nor that an arbitrary constructed
restart matches the supplied preterminal velocity without the explicit matching
interfaces.

## QNSED and physical QFA

The whole-space physical QFA target has the exact nonzero-data normal form:

```text
all-data QFA
↔ for every nonzero datum:
   at least one Leray-Hopf path
   + a smooth tail after every strict cutoff start
   + energy equality for the original weak gradient
   + unique future from the exact restart trace.
```

Current unconditional anchors include:

```text
a calibrated H1 restart before the physical cutoff on every supplied
nonzero-data weak path;
exact local H1 mild evolution from every H1 datum;
for every finite horizon H, one positive H1 ball whose paths extend more
than H past their own cutoffs;
nonzero finite-horizon examples;
strong L2 heat-trace approximation of every energy datum;
nonlinear mild approximations on positive intervals;
datum-only QFB localization around every later periodic slice and ball;
boxwise QFB witnesses with exact parabolic scaling and probe identities;
one common weakly convergent subsequence at all prescribed countable times.
```

The full target is reduced to two explicit analytical routes.

```text
native route:
  nonzero-data weak existence
  + all-positive-time tails for calibrated subcritical H1 restarts;

periodic route:
  box witnesses
  + identification of weak limits with the prescribed original path
  + nonlinear differential-term recovery
  + exact original-gradient energy/dissipation recovery
  + paired-future probe recovery.
```

A mixed pathwise receiver permits either route separately for each original path
and strict tail start. Finite H1-window weak–strong comparison is the sharp
native uniqueness frontier.

The historical WSL receipt at exact source revision
`37fdf3fe60a8f55f75f226c61307581a4bdb5058` covers only seven named local or
finite-horizon declarations. It does not certify current main, the recovery and
comparison structures, or the full physical QFA target.

## NSE smallness and 2D3C mechanisms

The PDE register distinguishes:

```text
critical homogeneous H^(1/2) smallness;
large independent 2D3C base plus small anisotropic remainder;
exact coordinate-invariant L² reduction to 2D NSE and a passive scalar.
```

The zero datum has an endpoint-independent exact theorem. For nonzero smooth
critical-small data, the B-Tier chain is critical absorption, exponential
decay, finite `L⁴_tL⁶_x`, H¹ continuation, and unrestricted Leray-Hopf
uniqueness. The current Lean root still receives an explicit
`AnalyticEndpoints` package.

`NSE_DECOMP_SMOOTH_SMALL` uses an independent global 2D3C base, not
`Π_j u(t)`, whose exact projected equation contains forcing from the remainder
self-interaction. Explicit high-frequency and large-shear examples show that
the critical-small and decomposition classes are incomparable.

`NSE_NOH.NSE_NOH` remains a frozen target for rough coordinate-invariant L²
data. Its conditional theorem still requires physical invariant splitting,
planar global NSE, a passive scalar, and exact three-dimensional reconstruction.

## Universal factor and `minFac` geometry

For every positive integer, divisor complementation

```text
d ↦ n/d
```

is an involutive order anti-equivalence. For `n>1`, the four canonical divisor
corners are:

```text
least prime atom        = minFac n;
greatest prime atom     = maxPrimeFactor n;
least prime coatom      = n/maxPrimeFactor n;
greatest prime coatom   = n/minFac n.
```

The divisor Mellin polynomial satisfies

```text
D_n(-s) = exp(s log n) D_n(s),
```

and its normalized Gibbs law is transported exactly from parameter `s` to
`-s` by complementation. The min-factor and max-proper kernels differ only by a
separable positive gauge. Prime-support endpoints satisfy the tropical laws

```text
minFac(ab)=min(minFac a,minFac b);
maxPrimeFactor(ab)=max(maxPrimeFactor a,maxPrimeFactor b).
```

The two prime endpoints coincide exactly for prime powers.

Separately, the analytic GP package recovers `Nat.minFac N` as the finite
divisor-spectrum ground state, free-energy limit, Gibbs-mean limit, and
logarithmic-slope limit. The exponential divisor kernel is a finite-rank
covariance kernel because every evaluation matrix is a Gram matrix.

These are universal structural and analytical identities, not faster
factorization algorithms or selected numerical results.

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

The total fallback map `S → Qrep_T` is surjective but has exact readout only on
`D_T`; it is not universal regularity.

M6 separates ambient reference-path density, smooth tangent density, relative
smooth density inside the admitted manifold, and finite-dimensional nullity of
the accessible radial frontier. Null frontier does not imply empty frontier or
nullity of the entire nonadmitted remainder.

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
DEF       definitional or canonical identity;
EXACT     finite or pointwise exact theorem;
LIMIT     analytic passage from explicit uniformity or convergence inputs;
EQUIV     conditional equivalence theorem;
RECEIVER  major closure from named work packages;
AX        visible selected research axiom;
TARGET    target-strength frontier or conjectural provider;
EVIDENCE  operational source, work, certification, and publication state.
```

An `iff` theorem does not prove either side. Replacing an opaque implication by
finite truncations or an explicit recovery structure is a real dependency
refinement, but the uniformity, comparison, or recovery hypotheses remain
substantive analytical work. Historical or package-local AX inputs remain
AX-backed after export.

## Evidence and execution

Historical and current receipts remain attached only to their exact source
commits, packages, targets, workers, runs, and attempts. Source publication or
a static register does not establish a native work pass, final certification,
database admission, or a compiled theorem binary.

The current V13 primitive source is registered and indexed, but no
request-bound native work pass for the combined primitive package is asserted.
The absence of such a receipt is recorded as unverified, not as failure.

Compilation requires an explicitly assigned native E-backed WSL Leaner worker
under [CI_WORKFLOW.md](CI_WORKFLOW.md) and [ci/workflow.json](ci/workflow.json).
Assistant-local Lean, Lake, kernel audits, and hashing are prohibited. No new
worker was assigned or dispatched for this documentation revision.
