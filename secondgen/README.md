# secondgen

**Project:** APERY_AHVR_GRAM_PFA  
**Repository:** `randogelist/attack-on-stokes`  
**Branch:** `main`  
**Status:** Research scaffold; mathematical bridges remain open.

## Identity and scope

`secondgen` is the dedicated research workspace for the proposed unified
arithmetic–functional–spectral program. Its central objective is to develop
APERY_AHVR_GRAM_PFA and its common P-functional architecture.

This is a supporting research project. It does not change the repository-wide
MMSM project goal, replace existing packages, or promote any conjecture or
endpoint to theorem status.

## Major checkpoints

1. **P_ADMISSION** — bring the relevant arithmetic and theoretical structures
   into one common P-functional interface.
2. **P_COHERENCE** — prove compatibility of the arithmetic, functional,
   algebraic, and spectral representations on their specified common domains.
3. **UNIVERSAL_P_REALIZATION** — construct faithful forward realization and
   the required reconstruction maps.
4. **GLOBAL_P_CLOSURE** — establish coverage, separation, and exact recovery of
   the specified arithmetic relation structure.
5. **UNIVERSAL_ARITHMETIC_SPECTRAL_THEOREM** — extract downstream results only
   after the preceding obligations have been proved.

P_ADMISSION is the principal convergence node and is frozen as a strategic identity. It is not itself a proof of
faithfulness, completeness, or any downstream independence conjecture.

Its cross-package attachment to the FDSP₂/GP/HVR/Royal Court program is recorded in
[Irrationality-operator/FDSP2_GP_HVR_ROYAL_COURT_INTERTWINER/P_ADMISSION_STRATEGIC_ANCHOR.md](../Irrationality-operator/FDSP2_GP_HVR_ROYAL_COURT_INTERTWINER/P_ADMISSION_STRATEGIC_ANCHOR.md).
That record preserves P_ADMISSION as an external anchor, not an S08 prerequisite,
and keeps the canonical undeformed GP measure distinct from the code-dependent
S02 derived measures until an explicit common-moment map is proved.

## PNT-DAI receiver attachment

The relation-sensitive PNT-DAI receiver is attached to P_ADMISSION through [DAI/PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md](../DAI/PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md). Both use the same canonical odd-zeta derivative coordinates and evaluated polynomial gradient. The PNT-DAI moment combination is the P-functional evaluated on the Mangoldt moment tangent. Its canonical measure μ_Λ is distinct from the ordinary GP measure and the code-dependent S02 measures. The historical generic conditional receiver has a native pass under explicit assumptions; the newer Joint* direct receiver remains unverified. CX_PNT_DAI is the relation-sensitive annihilation condition, not classical RH/PNT, and is source-claimed equivalent to OZDI for canonical moment data. Deriving it from upstream RH/PNT/spectral assumptions remains the main analytical frontier.

## Foundational research engines

- **Apéry arithmetic:** recurrence data and the classical Apéry limit for
  `zeta(3)`, used as an arithmetic normalization anchor.
- **FDSP_1:** prime-local resolvent and moment structures.
- **FDSP_2:** deformed Dirichlet families and their analytic jets.
- **FDSP2_HYPERTRANSCENDENCE:** functional differential algebraic
  independence; keep this distinct from numerical algebraic independence of
  special values.
- **KING / Royal Court:** algebraic rank and admissible specialization
  mechanisms, with each transfer theorem stated explicitly.
- **GP/HVR Gram:** arithmetic moment measures, Gram kernels, and their
  completions.
- **QQRH:** proposed faithful spectral-closure input; assumptions and exact
  scope must remain visible.
- **AHVRPNT:** prime-power and spectral reconstruction interfaces.

## Proposed dependency spine

```text
Foundational engines
  ├── Apéry arithmetic ──> GP moment space ─────────┐
  ├── FDSP_1 ────────────> prime-local resolvents ──┤
  ├── FDSP_2 ────────────> boundary-jet bridge ─────┤
  │     └── FDSP2 hypertranscendence               │
  ├── KING / Royal Court ─> rank-transfer bridge ───┤
  └── QQRH / AHVRPNT ─────> spectral interfaces ────┤
                                                    v
                                               P_ADMISSION
                                                    |
                                               P_COHERENCE
                                                    |
                                         UNIVERSAL_P_REALIZATION
                                                    |
                                            GLOBAL_P_CLOSURE
                                                    |
                              UNIVERSAL_ARITHMETIC_SPECTRAL_THEOREM
```

This is a proposed dependency architecture. Arrows represent proof obligations,
not established implications.

## Initial work packages

1. `FDSP2_BOUNDARY_REALIZATION` — derive the exact boundary-jet coefficient
   identity and separately establish any required specialization-transfer
   theorem.
2. `APERY_GP_MOMENT_FOUNDATION` — define the discrete positive moment measure
   and prove its moment identities, including the total-mass normalization
   `mu_GP(total) = zeta(3)`.
3. `APERY_AHVR_GRAM_INTERTWINING` — construct and prove the arithmetic-to-
   spectral Gram correspondence under the actual AHVRPNT hypotheses.
4. `KING_ROYAL_COURT_RANK_TRANSFER` — identify the precise rank and
   specialization statements needed by the P-functional.
5. `P_ADMISSION` — define the relation space, evaluation functional,
   differential P-functional, and graded polynomial representation.
6. `P_COHERENCE` — prove commutativity of the required diagrams and
   compatibility of evaluation, Gram pairing, deformation, and reconstruction.

## Mathematical conventions

For (k,m\geq 0), define
[
  Z_{k,m}=\zeta^{(m)}(2k+3),\qquad
  d\mu_{GP}(t,x)=
  \sum_{n\geq1}n^{-3}\,
  \delta_{(n^{-2},\log n)}(t,x).
]
Then
[
  \int t^kx^m\,d\mu_{GP}
  =(-1)^m\zeta^{(m)}(2k+3),
  \qquad
  \mu_{GP}(\Omega)=\zeta(3).
]

These identities provide an exact moment and Gram foundation. They do not by
themselves establish algebraic independence, FDSP specialization transfer,
AHVRPNT intertwining, or QQRH faithful closure.

Use a graded tensor construction when representing polynomial products of
coordinates; do not treat a linear feature space as if it automatically
represented products.

## Evidence discipline

Every endpoint must retain its actual status:

- **AX:** authenticated theorem or identity available as an established input.
- **CX:** explicitly admitted conjectural assumption.
- **WX:** unresolved mathematical derivation.
- **BX:** complete on-paper derivation awaiting Lean verification.

A proposed diagram, source scaffold, positive Gram form, isometric embedding,
or functional independence theorem does not automatically prove numerical
specialization independence. An isometry does not imply surjectivity or
transport of polynomial evaluation. Every such bridge must be proved with
its domains and hypotheses explicit.

No Lean, Lake, kernel audit, or assistant-local compilation is performed in
this research scaffold. Native verification requires a separately authorized,
exact target and assigned E-backed worker under the repository's operational
contract.


## PreLean workspace

The current static preparation is in [PreLean/README.md](PreLean/README.md).
The separate Lean 4.33.0 package is configured by [lakefile.toml](lakefile.toml)
with opt-in library target `SecondgenPreLean`.

Initial source:
- `PreLean/Spine/Arithmetic/GPFiniteGram.lean`
- `PreLean/Spine/Arithmetic/AperyAnchor.lean`
- `PreLean/Spine/Admission/PFunctional.lean`

The FDSP2 boundary coefficient derivation is documented in
`PreLean/FDSP2_BOUNDARY_JET_DERIVATION.md`.

No local or remote Lean build has been run for this package. The package and
source remain PRELEAN until static review and an explicitly authorized native
worker check.
