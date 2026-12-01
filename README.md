# Attack on Stokes — GGH regular representation

**B-Tier | GGH_REGULAR_REPRESENTATION | native GGH root open**

The user-designated project goal is the [GGH regular representation](PROJECT_GOAL.txt):

```text
C_INF_SIGMA_0 -> GGH representative space -> REGULAR
```

The representative readout is surjective onto the ordinary NSE regularity domain, not necessarily injective. The stronger smooth-data admission target requires a representative of every smooth initial datum, preserving its initial trace; that coverage and global continuation remain open. The first active conditional bridge is `GGH_REGULAR_REPRESENTATION_SURJ` (R01–R03).

The original [native GGH target](GGH_ENDPOINT.txt), its exact proposition in [GGH.lean](GGH.lean), and Candidate 1 remain supporting mathematical infrastructure. The frozen seven Main edges M01–M07, critical admission register, and existing Lean source are retained unchanged. A representation proof must not use universal native regularity as an unstated premise.

## Main frontier — representation, structure, density and two conjectures

The [main frontier theorem register](endpoints/MAIN_FRONTIER.txt) and
[machine-readable M1–M8 index](endpoints/MAIN_FRONTIER.json) define the
public package. **M1–M6 form the independent common theorem tree.**

| Main | Statement | Role |
| --- | --- | --- |
| M1 | `GGH_SURJECTIVE_REPRESENTATION` | Common theorem target |
| M2 | `GGH_SMOOTH_READOUT_FIDELITY` | Common theorem target |
| M3 | `GGH_REGULARITY_READOUT` | Common theorem target |
| M4 | `GGH_GLOBAL_HILBERT` | Common theorem target |
| M5 | `GGH_LOCAL_FRECHET_LIE` | Common theorem target |
| M6 | `GGH_SMOOTH_HILBERT_DENSITY` | Common theorem target |
| **M7** | `GGH_C` | Constructive conjecture — open |
| **M8** | `GGH_O` | Ehrenfest obstruction conjecture — open |

```text
M1  C_INF_SIGMA_0 --> GGH smooth-readout quotient (surjective)
M2  GGH smooth-readout quotient --> C_INF_SIGMA_0 (faithful on admission)
M3  GGH exact admitted readout --> ordinary NSE regularity
M4  GGH ambient space: complete Hilbert geometry
M5  GGH smooth tangent fibres: local Frechet Lie structure
M6  GGH / C_INF_SIGMA_0: compatible density and null accessible frontier
                    |
          Shared DU/EH theorem support
                    |
          +---------+---------+
          |                   |
       M7: GGH_C           M8: GGH_O
   Full exact admission   Actual Ehrenfest obstruction
```

M6 specifies density of the smooth initial/reference cores in the
compatible Hilbert spaces, density of the smooth Lie tangent directions
in their closed Hilbert tangent fibres, and density of smooth admitted
data relative to the open critical admitted domain. It retains the
independent null-frontier measure theorem in every finite-dimensional
linear section. These statements do **not** establish density of
regular data in the entire ambient smooth phase space or nullity
of its whole nonadmitted remainder.

The total representation may retract nonadmitted inputs to regular
outputs; exact-datum fidelity is guaranteed only on the admitted
domain. The smooth-readout quotient is not the whole ambient Hilbert
space. M7 asks for full exact fidelity, not merely the M1 surjection.
M8 asks for an actual accessible obstruction necessarily carrying
infinite oriented Ehrenfest flux. DU and EH are shared theorem support,
not premises of the independent tree. The two open outcomes are
logical complements under native calibration. AB63 is the constructive
Ehrenfest/Osgood estimate. Use fixed target QFB time only with a
matching independent tail; otherwise use all finite horizons.

The public index migration is recorded in MAIN_FRONTIER.json.
The original implementation M01–M07, AB01–AB64, project goal and
source-bound evidence remain unchanged: 44 designated audits and
26 additional compiled declarations, not new certification of this tree.

## Forced extension and optional threshold link

The [forced frontier register](endpoints/FORCED_FRONTIER.txt) adds
a separate source-grounded forced-NSE package without changing the
unforced M1–M8 tree.

| Main | Statement | Scope |
| --- | --- | --- |
| M9 | `FDSN_ALL_DIMENSIONAL_EXTENSION` | Exact graph action; concrete regular witnesses in every finite dimension; periodic singular suspension from the pinned 3D seed, R3 and cylindrical families |
| M10 | `FORCED_ANALYTICAL_CRITICAL_COMPENSATION` | Forced critical energy, intrinsic action, unit compensation, terminal trace-one law and separate closed regular-core budget |
| M11 | `PC_D_Q_CRITICAL_THRESHOLD_LINK` | Optional FK/GP unit-root structural adapter |

M9 imports the external 3D seed statements from the pinned source
`f9e8bc5b38b6e212696e8a30e3e91517af887bbd`. The higher-dimensional periodic suspension
is exact; pure finite-energy Euclidean singular lifts for n>3 remain
open (TFRL_n). The graph action and manufactured smooth witnesses
are all-dimensional. No forced result is an unforced counterexample.

M10 retains the exact scalar compensation identity
`q_s + integral(q_s rho) = 1` and terminal trace one iff infinite
intrinsic action. The latter characterizes the normalized terminal
measure; an actual singular witness requires the native continuation
theorem and source seed. The closed forced admission budget
`D/r^2 <= 1`, including equality, and cutoff one are distinct.
M11 compares this architecture to the finite FK root
`(R+1) theta_R(p_R)=1`; it asserts no PDE/FK equivalence.

The master presentation has 8 unforced entries, 2 forced entries,
and 1 optional entry. The existing project goal and the unforced
common theorem remain unchanged. No new proof execution or promotion.

## Supporting conditional spine

[Netcup run 46600150224](https://github.com/randogelist/attack-on-stokes/actions/runs/46600150224) at source `910c5063e4754b3b7eeb2ca7093cd9ad40fd6327` passed all 13 modules and 31 designated theorem-level axiom audits. See [retained evidence](evidence/netcup/46600150224.json). This is a conditional work pass, not production final certification, native PDE coverage, a proof of the new representation endpoints, unconditional GGH, or a retirement authorization.

- [Endpoint register](endpoints/EDGE_REGISTER.txt): existing M/P/E indices.
- [Bridge register](endpoints/BRIDGE_REGISTER.txt): supporting implications and unresolved inputs.
- [Critical admission](endpoints/CRITICAL_ADMISSION.txt): strict response, closed heat budget and layered admission.
- [Spine](Spine/README.md): conditional source and dependency structure.
- [State](endpoints/STATE.json): project goal and source-bound evidence status.
- [Netcup setup and retirement](ci/netcup/README.md): deployed work-test infrastructure and closure-gated retirement.

Lean 4.33.0 and the pinned Mathlib foundation are retained on Netcup for authorized work tests. No provider pin has been adopted, production registration is unarmed, and local Lean/Lake/kernel execution and GitHub CI compilation are forbidden.

## Injectivity frontier

The certificate readout `pi` remains many-to-one. For a total regularity
retraction `P` on smooth data which fixes all already regular data,
`GGH_INJECTIVITY_IFF_CLOSURE` expresses injectivity iff all smooth data
are regular. The meaningful native construction of P and its injectivity
are open. See [R01–R03 representation](Spine/M07/RegularRepresentation.lean)
and [R08–R13 retraction](Spine/M09/RegularRetraction.lean).
The extended 15-module/44-endpoint spine passed the Netcup work audit at
`bb6d99b915ffdac787f5f8a8fad8a8e7f1cb3791` ([run 46603265952](https://github.com/randogelist/attack-on-stokes/actions/runs/46603265952)).
See [exact work-pass evidence](evidence/netcup/46603265952.json).
`GGH_INJECTIVITY_IFF_CLOSURE` has no axiom dependencies. Its conditional
equivalence is not a proof of native injectivity, and the native calibration,
global retraction, and coverage remain open. The older work-pass receipt is
retained unchanged. Production certification remains outstanding.

## Reference stability and retraction topology

[Netcup run 46604876333](https://github.com/randogelist/attack-on-stokes/actions/runs/46604876333) at source `0828341ed4f743f20d8f1aa45308a203eb13e738` passed all 15 modules and the unchanged 44 designated audits. Six new theorems compiled, including the inverse/density surjectivity bridge and continuity/injectivity equivalence. Their separate endpoint audit remains pending; do not report 50 audited declarations. See [evidence](evidence/netcup/46604876333.json) and the [native calibration route](endpoints/NATIVE_REFERENCE_CALIBRATION.txt). Actual NSE calibration and the native global injectivity conjecture remain open.

## Finite causal cell inverse

[Netcup run 46606225197](https://github.com/randogelist/attack-on-stokes/actions/runs/46606225197) at `5e649cac572b1bcceb8283f5014ef50253b5a395` passed 15 modules and the unchanged 44 designated theorem audits. The nine additional finite-cell lemmas, including the bounded two-sided inverse and conditional surjectivity from cell calibration, compiled. Together with the six previous auxiliary theorems this gives 15 additional compiled declarations, not 59 individually audited endpoints. See [evidence](evidence/netcup/46606225197.json) and the [native calibration register](endpoints/NATIVE_REFERENCE_CALIBRATION.txt). Actual NSE cell calibration and global coverage remain open.

## All-dimensional closure architecture (proposed)

[Seven closure-level packages and nineteen indexed bridges](endpoints/ALL_DIMENSIONAL_CLOSURE_PLAN.txt) identify the native realization, finite-cell response, regular representation, datum-amplitude continuation, universal no-escape frontier, native readout, and globalization. The principal open estimate is the critical action bound along an existing lifted branch (AB11); the alternative normal-flow and modified-flow routes remain available. Existing proof evidence and source are unchanged. This is a B-Tier dependency plan, not an unconditional regularity theorem.

## Differential closure architecture (preferred B-Tier route)

The [differential theorem and conjecture](endpoints/DIFFERENTIAL_CLOSURE.txt)
and [machine-readable research index](endpoints/DIFFERENTIAL_CLOSURE_ENDPOINTS.json)
add AB20–AB64, retaining AB01–AB19 and all original Main edges.
The proposed Fréchet representation (AB21) and energy-controlled
arithmetic coordinate lead to **AB63 GGH_PRIME_OSGOOD_CONDITION**,
the principal open differential domination estimate. **AB64
GGH_PRIME_OSGOOD_CLOSURE** is its conditional no-escape theorem,
not a proof of the conjecture. The logarithmic amplitude measure
and finite tower charges do not require a separate doubling theorem.
Use the fixed target QFB horizon only with a matching independently
proved tail; otherwise use all finite horizons. AB11 and other
coverage providers remain alternative research routes.

The 45 newly indexed bridges are mathematical research entries,
not new Lean signatures. The exact 44 audited endpoints and 15
additional compiled theorem bodies retain their existing evidence;
no compiler policy, source, root, active native construction batch,
or project goal has been changed.

## Orthogonal causal cut calibration

[Netcup run 46618951252](https://github.com/randogelist/attack-on-stokes/actions/runs/46618951252)
at `5287a726f615b4f0b42bfabe63a116936ed5b26b` passed the 15-module build (12 reused, 3 rebuilt)
and the unchanged 44 designated audits. Six new orthogonal-cut
theorems compiled: the diagonal and causal remainder are constructed
from nested cuts, Pythagorean splitting, causality and local smallness.
There are now 21 additional compiled theorem bodies, not 65
individually audited endpoints. See [exact evidence](evidence/netcup/46618951252.json).
The [native calibration register](endpoints/NATIVE_REFERENCE_CALIBRATION.txt)
also records a finite-horizon inhomogeneous Stokes/Fourier analytical
route for both domains. Its native formal realization and AB63 remain open.

## Finite spectral Stokes calibration

[Netcup run 46620944769](https://github.com/randogelist/attack-on-stokes/actions/runs/46620944769)
at `bf74ecb0636edbbbac47e8626a85629649b7c3ab` passed all 15 modules and the unchanged 44 designated
audits. Five additional theorem bodies compiled: the real spectral
square completion, modal and finite-sum energy inequalities, accumulated
inhomogeneous energy budget, and forced-mode construction from a
specified primitive. There are now 26 additional compiled declarations,
not 70 individually audited endpoints. See [evidence](evidence/netcup/46620944769.json).
Native Fourier/Bochner completion, Stokes trace realization and AB63
remain open; the root statement and compiler policy are unchanged.
