# secondgen PreLean dependency map

## Directed graph

```text
Apéry recurrence / Apéry limit
          |
          v
GP discrete moment measure -----> GP Gram (positive semidefinite)
          |                                  |
          |                                  v
          |                         graded polynomial moments
          |                                  |
          v                                  v
FDSP2 coefficient code -> boundary-jet identity -> P_ADMISSION
          |                                  ^
          v                                  |
FDSP2 functional hypertranscendence          |
          |                                  |
          v                                  |
boundary/specialization transfer (WX) --------+

FDSP1 prime-local resolvents -----------------+
KING / Royal Court rank-transfer (WX) --------+
                                              |
                                              v
                                         P_COHERENCE
                                              ^
                                              |
AHVRPNT resonance -> polarized Gram bridge (WX)
QQRH faithful-nullspace provider (CX/WX)
                                              |
                                              v
                                  UNIVERSAL_P_REALIZATION
                                              |
                                              v
                                      GLOBAL_P_CLOSURE
```

Arrows are intended dependency edges, not proved implications.

## Module proposal

```text
secondgen/
  README.md
  PreLean/
    PRELEAN_AUDIT.md
    DEPENDENCY_MAP.md
    APERY_AHVR_GRAM_PFA_B-TIER.txt
    LeanPlan.md
    main.lean                 # create only after package/import design is fixed
    Spine/
      Foundations/
      Arithmetic/
      FDSP/
      Admission/
      Coherence/
      Realization/
      Closure/
```

## Import rules

- `Foundations` contains only definitions and independently established
  imported interfaces.
- `Arithmetic` may import the GP moment and Apéry recurrence foundations.
- `FDSP` may import the exact parent FDSP2 package, but boundary transfer is
  a separate theorem and must not be hidden inside a wrapper.
- `Admission` imports the arithmetic and FDSP interfaces and defines the
  relation/evaluation objects. It must not import Coherence or Closure.
- `Coherence` imports Admission and the independent AHVRPNT / QQRH /
  rank-transfer interfaces.
- `Realization` imports Coherence and constructs forward/reverse maps.
- `Closure` imports Realization and proves the relation-kernel theorem.

No circular import is permitted. In particular, P_ADMISSION must not depend
on GLOBAL_P_CLOSURE or on the target algebraic-independence conclusion.

## Evidence labels

- AX: established theorem/identity with source and scope.
- CX: explicit conjectural input.
- WX: unresolved mathematical obligation.
- BX: complete on-paper derivation awaiting Lean verification.

A source file existing, a parent package having a historical work pass, or a
diagram being commutative by intention does not change these labels.

## Uploaded master.txt integration

The 48-entry register is audited in
`MASTER_TXT_PRELEAN_AUDIT.md`. Direct candidate providers are A02
(Apéry ζ(3)), A06-A12 (FDSP2), A16 (von Mangoldt), A25-A27 (Fourier/HVR),
A32-A34 (moment / derivative / Carleman), and A39-A47 (finite QQRH/angular
region). A01/A03/A04 are downstream odd-zeta consequences; A05 is an RH
equivalence criterion rather than RH; the PDE, phase, Ising and numerical
branches are not initial secondgen dependencies.

All declarations in master.txt are Lean axioms in that register. Reuse an
existing theorem source where available. Do not copy the full register into
secondgen as an assumption file.

## GP moment reconstruction

`GP_STRICT_GRAM_DERIVATION.md` proves strict positive definiteness of every
finite limiting GP Gram block and eventual full rank of finite truncations.

`GP_MOMENT_DETERMINACY.md` proves that the GP x-marginal and all
t-weighted x-marginals satisfy Carleman, then uses Hausdorff determinacy on
the compact t-fibres to identify the full two-variable measure from all
mixed moments. This supplies a precise candidate measure-uniqueness bridge
for P_COHERENCE. AHVRPNT must still be shown to produce a positive measure
on the same domain with the same mixed moments.

## P-admission differential meaning

`P_ADMISSION_DIRECTIONAL_DERIVATIVE.md` supplies the exact chain-rule
interpretation of the P-functional. The finite relation is evaluated at the
arithmetic coordinate vector, and its tangent action is the directional
derivative of polynomial evaluation. This is a finite algebraic identity;
the arithmetic deformation-rank and relation-persistence hypotheses remain
separate WX obligations.

## P_ADMISSION convergence node

`Spine/Admission/PAdmissionNode.lean` is the first concrete convergence
interface. A finite node carries:
- a finite coordinate set;
- a polynomial and its exact relation-to-zero condition;
- finite support of the formal partial derivatives;
- an admissible tangent vector;
- a finite GP Gram cutoff and coefficient family.

It exposes both the differential P-functional and the GP Gram energy at the
same node. The Gram energy is nonnegative by the finite GP sum-of-squares
theorem. No equality between these two observables is asserted yet; deriving
the deformation/Gram compatibility is a P_COHERENCE obligation.

## P-functional Riesz representation

`P_ADMISSION_GP_RIESZ_REPRESENTATION.md` derives the unique finite-block
GP-Gram representative of the P-functional. The finite node now carries an
explicit `rieszCoefficients` vector and a `gramRepresentation` witness.
This makes the P-functional/Gram compatibility a visible field obligation,
not an inferred equality.

## AHVRPNT correction

`AHVRPNT_INTERFACE_AUDIT.md` inspects the actual prime-power moment and
Poisson-kernel zero-measure sources. AHVRPNT's spectral measure is distinct
from the GP arithmetic measure. P_COHERENCE must construct a specific
test-function transform/intertwiner; no direct equality of the two measures
is assumed.


## P-admission constructor boundary

`P_ADMISSION_NODE_CONSTRUCTION.md` records the exact construction route.
The current `PAdmissionNode` is a data structure carrying explicit
strict-positivity and Gram-representation witnesses. It is not yet a
constructor from an arbitrary arithmetic polynomial relation. The missing
Lean chain is: finite matrix expansion -> strict positive definiteness ->
matrix invertibility -> Riesz vector (K^{-1}g) -> representation identity.


## FDSP2 boundary tangent rank

`FDSP_BOUNDARY_PRODUCT_JACOBIAN.md` gives a finite product deformation
whose coordinate functions are independently dilated mixed jets of the same
parent FDSP2 transform. The boundary Jacobian is diagonal and every entry is
nonzero by coefficient positivity and the real zeta derivative Dirichlet
series. This supplies a concrete separating tangent for any nonzero
minimal-relation gradient. It closes the abstract tangent-rank obligation on
paper, but not numerical algebraic independence or positive-t
hypertranscendence specialization.


## Constructive finite P-ADMISSION

`P_ADMISSION_FINITE_GRAM_CONSTRUCTOR.md` gives the finite sum-of-squares /
matrix-quadratic identity and constructs the unique Riesz vector by
(r=K^{-1}g) once a strict finite-cutoff Gram certificate is supplied.
The current PAdmissionNode remains a witness-carrying interface until the
matrix inverse constructor is implemented in Lean.

## Boundary relation-persistence obstruction

`P_RELATION_PERSISTENCE_OBSTRUCTION.md` shows that function-germ
algebraic independence and a nonzero boundary derivative do not rule out a
numerical boundary relation. WX-01 therefore needs an actual relation lift
or persistence theorem. BX-10 is a transversality result only.


## External FDSP₂ / GP / HVR attachment

The strategic P_ADMISSION identity is frozen as an external convergence anchor. Its finite compatibility with the S01–S04 branch is specified in [P_ADMISSION_GP_HVR_COMPATIBILITY.md](../../Irrationality-operator/FDSP2_GP_HVR_ROYAL_COURT_INTERTWINER/P_ADMISSION_GP_HVR_COMPATIBILITY.md). The q=0 code-dependent S03 HVR moment matrices produce a block-Hankel Gram Kᶜ on the secondgen (k,m) coordinates. Since A_c(t)≥1, Kᶜ dominates the canonical GP Gram K⁰, so the existing strict-Gram cutoff transfers to Kᶜ. The same finite P-functional has Riesz representatives in both geometries, related by r_c=(Kᶜ)⁻¹K⁰r₀.

This is a finite-dimensional on-paper compatibility bridge, not an identification of the canonical GP measure with the code-dependent measure. It does not prove relation persistence, numerical relation elimination, AHVRPNT test-function compatibility, or GLOBAL_P_CLOSURE. P_ADMISSION remains an anchor; the S01–S08 route does not depend on it.


## PNT-DAI / Mangoldt-HVR attachment to P_ADMISSION

See [DAI/PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md](../../DAI/PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md). The exact common interface is the evaluated gradient g_(k,m) of P at Z_(k,m)=ζ^(m)(2k+3). The PNT-DAI moment combination equals the existing P-functional applied to h_s(k,m)=(-1)^m D.moment(m,s+2k+3). For canonical von-Mangoldt moment data this is a Mellin transform against μ_Λ=ΣΛ(n)n^(-3)δ_(n^(-2),log n). Keep μ_Λ distinct from μ_GP and from S02's code-dependent μ_(c,q).

The DAI coefficient b_P(n−1) is shared with the square-pole PFA resolvent H_P(z), while the PNT-DAI Dirichlet series uses Λ(n)b_P(n−1). Hence relation-sensitive moment annihilation implies prime coefficient vanishing and elimination of prime-square residues, followed by the existing direct prime detector. The historical generic conditional receiver has a native pass under explicit assumptions. The newer Joint* direct route and its CX_PNT_DAI_iff_OZDI theorem are source-present but not covered by that historical pass. CX_PNT_DAI is itself the relation-sensitive annihilation condition; it is not derived from classical RH/PNT by the receiver.
