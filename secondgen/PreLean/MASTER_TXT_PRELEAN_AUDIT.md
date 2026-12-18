# secondgen — master.txt PreLean audit

**Source:** uploaded `master.txt`, 371 lines, headed “A-Tier · 48 endpoint axioms · Lean 4.33.0”.  
**Scope:** map the 48 declarations into APERY_AHVR_GRAM_PFA and identify reusable source endpoints, explicit assumptions, and irrelevant branches.  
**Status:** static source audit only; no Lean execution or evidence promotion.

## 1. Critical interpretation

The uploaded file is a register of 48 Lean `axiom` declarations. Its A-Tier labels describe the registered endpoint class, but the declarations in this file are assumptions at the Lean level. A declaration copied from this register into a new target would remain an axiom dependency unless replaced by an imported theorem with a verified dependency closure.

Therefore secondgen must not import the whole master register as a proved foundation. It should:
- reuse source theorem packages where actual theorem declarations exist;
- isolate unavoidable assumptions in explicit provider structures;
- never convert an axiom label into a proof status;
- import only the subset needed by the secondgen spine.

## 2. Directly relevant to APERY_AHVR_GRAM_PFA

| Master ID | Registered endpoint | Secondgen role | PreLean treatment |
|---|---|---|---|
| A02 | `Zeta3Original.ORIGINAL_ZETA3_RIEMANN_NO_RATIONAL` | Apéry arithmetic anchor | Prefer existing theorem source `attack-on-zeta/zeta3-original/Zeta3Original/Endpoint.lean`; do not redeclare the master axiom. Its README records original Apéry–Beukers provenance and a dedicated native work-check contract. |
| A06 | `FDSP2_HYPERTRANSCENDENCE` | Functional independence engine | Import the existing `Irrationality-operator/FDSP2_HYPERTRANSCENDENCE` theorem source, not a copied axiom. Scope is function/germ jets over the specified coefficient field. |
| A07 | `FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE_native` | Arithmetic/Dirichlet independence provider | Separate adapter; inspect exact source theorem and coefficient field before use. |
| A08 | `FDSP2_HYPERTRANSCENDENCE_CHARACTER` | Character-twisted FDSP branch | Reuse parent theorem; retain fixed-character quantifier and base-field scope. |
| A09 | `FDSP2_HYPERTRANSCENDENCE_TWIST` | Bounded-multiplier FDSP branch | Reuse parent theorem; retain the exact Twist hypotheses. |
| A10 | `FDSP2_HYPERTRANSCENDENCE_GERMS` | Joint germ independence | Reuse parent theorem; this is the germ-level result, not a numerical boundary-value result. |
| A11 | `ordinary_with_argument` | Ordinary shifted Dirichlet derivative subfamily | Reuse theorem as a subfamily endpoint. |
| A12 | `FDSP2_CONTINUUM_DILATIONS` | Continuum-indexed functional family | Reuse theorem; does not imply arbitrary numerical specialization independence. |
| A16 | `HVRNativeArithmeticZeta.mangoldt_mul_zeta_apply` | von Mangoldt / zeta arithmetic interface | Import only after locating a theorem-backed source and exact declaration. |
| A25 | `Emperor.ANALYTICAL_EMPORER_IDENTITY` | Candidate arithmetic/Fourier realization interface | Relevant as a possible realization provider, but its source is a separate NSE/arithmetic Fourier package; do not make it a dependency until the required map is specified. |
| A26–A27 | HVR phase Lipschitz and integral bound | Continuity/control of spectral deformation | Optional supporting estimates; not a substitute for Gram faithfulness or AHVRPNT resonance. |
| A32 | Continuous-weight moment pencil with real-rooted determinant | Moment/Gram spectral structure | Potentially relevant to positivity and rank; exact parameter and pencil domains must be imported. |
| A33 | Lagrange derivative-matrix pole factorization | Derivative Gram/rank algebra | Potentially relevant to the P-functional dual/rank layer; not yet connected to the GP kernel. |
| A34 | Carleman divergence from factorial growth | Moment determinacy / uniqueness | Candidate tool for moment-problem closure; requires a precise bridge from the GP moments to the Carleman sequence. |
| A39–A45 | QQRH fixed/bounded slopes and angular profile estimates | Explicit zero-free spectral inputs | These are finite-slope/region statements. They do not alone give all-slope or cofinal QQRH. |
| A46–A47 | AngularMaster slope 13 and known-region slope bound | Additional QQRH/RH geometry | Keep the distinct `AngularMaster.QQRH` type separate until a proved equivalence with `QQRH` is imported. |

## 3. Adjacent but not initial secondgen dependencies

| Master ID | Endpoint family | Why not in the initial spine |
|---|---|---|
| A01 | Irrational value in every odd window | Downstream odd-zeta arithmetic consequence; not needed to define P-admission. |
| A03 | ζ(7) denominator lower bound | A specialized arithmetic consequence, not a foundation for the GP Gram space. |
| A04 | Shakatol zeta-value/derivative transcendence disjunction | Downstream result; its disjunctive statement does not give the full PFA relation ideal. |
| A05 | RH iff theta-zero condition | An equivalence criterion, not RH itself and not a Gram faithfulness theorem. |
| A13–A15 | Prime root-depth, infinite roots, Monster count | Potential prime-admission inputs, but no demonstrated map to the secondgen FDSP/GP index set. |
| A17–A24 | Fluid regularity, NSE/Euler statements, stopped budgets | Separate PDE branch; do not include in the arithmetic-spectral spine without an explicit bridge. |
| A28–A31 | Time bump and phase/triad identities | Separate FDSN phase-modulation branch; possible later deformation provider, not an initial dependency. |
| A35–A38 | Arccos, NSE small-data, Ising, square-loop numerics | No established dependency on P-admission or the GP/AHVR Gram construction. |
| A48 | SemiNativeGRH factorial-product bound | Potential arithmetic estimate, but no current derivation into the GP moment or P-functional chain. |

## 4. Source checks already made

### A02 — Apéry ζ(3)

The repository contains:
- `attack-on-zeta/zeta3-original/README.md`;
- `attack-on-zeta/zeta3-original/Zeta3Original/Endpoint.lean`.

The endpoint file proves the registered complex-value statement by applying
`Zeta3Anchor.ZETA3_IRRATIONAL`. The README identifies the preserved
Liu–Zhang–Zhi Apéry–Beukers source, the original proof spine, Lean 4.18
provenance, and a dedicated worker-check contract. This is a better source
candidate than duplicating A02 as an axiom in secondgen. Its Lean 4.18 package
is not automatically compatible with the secondgen Lean 4.33 package.

### A06–A12 — FDSP2

The repository contains the parent package
`Irrationality-operator/FDSP2_HYPERTRANSCENDENCE`.

The README records an R4 native work pass for request
`fdsp2-hyper-1bf004de-e01-r3`, verified source revision `c82cc4f4`,
exit code zero, and 3,744 compiler jobs. The README also states that final
certification, database admission, and publication certification remained
outstanding.

The current `main.lean` file header says that its source candidate has not
been submitted to a worker. These statements may refer to different revisions.
Before importing the current parent as a verified dependency, bind the exact
current source commit and its dependency closure to the historical work-pass
receipt. Until reconciled, secondgen records the historical R4 pass without
promoting the current source revision.

The parent README explicitly says FDSP2 proves algebraic independence of
function/germ jets over its stated coefficient field. It does not assert
algebraic independence of numerical odd-zeta values. The public `Jet` labels
use positive real dilation (t>0), while the parent `mixed_eval` analytic
identity accepts arbitrary complex (t). This supports the boundary
coefficient identity at (t=0), but not numerical algebraic independence at
that boundary.

### A16 — von Mangoldt divisor identity

The existing OZI source audit names this endpoint as an external AX anchor,
but its arithmetic module explicitly says the Mangoldt convolution bridge
and subsequent minimal-degree relation / dominant-prime response are paper
endpoints not yet formalized. Importing A16 alone does not close those bridges.

### A39–A47 — QQRH

The repository has a RemoteQQRH package and a verification record. The
verification record reports Lean 4.33.0, upstream revision
`ae2d1401c94fa8d4c3c2d178d8a2965df0010718`, 110 upstream modules, 111
freshly built modules, and axiom audits for the named QQRH/RHMaster
declarations. The README records the precise scope: finite slopes and a
bounded angular region, with a remaining angular derivative sign condition
for full RH equivalence. This is stronger evidence than treating the master
file's copied axiom stubs as the source, but it still does not give global
cofinal QQRH or the secondgen Gram nullspace theorem.

## 5. Corrected secondgen dependency spine

```text
Apéry source theorem (A02) --------------------┐
                                               |
FDSP2 source theorem family (A06-A12) ---------|
                                               v
                                      FDSP2 boundary adapter
                                               |
                                      GP moment coordinates
                                               |
A16 Mangoldt / Dirichlet arithmetic -----------|
                                               |
A32-A34 moment / derivative / Carleman -------|
                                               v
                                           P_ADMISSION
                                               |
A39-A47 finite QQRH / angular providers ------|
                                               |
A25-A27 optional Fourier/HVR realization -----|
                                               v
                                         P_COHERENCE
                                               |
                                    UNIVERSAL_P_REALIZATION
                                               |
                                        GLOBAL_P_CLOSURE
```

All arrows are candidate dependencies and proof obligations, not established
implications. The A02 source, FDSP2 source, QQRH source, and master register
must retain separate toolchain and evidence provenance.

## 6. PreLean decisions

1. Do not copy all 48 axioms into secondgen.
2. Do not put A02, A06–A12, or A39–A47 into a generic assumption bundle when a
   source theorem package is available.
3. Keep the master axiom file as a declaration inventory, not as the proof
   foundation.
4. Import FDSP2 only through a narrow adapter that exposes the exact function
   family, field, domain instance, and theorem scope.
5. Keep boundary-value transfer, numerical independence, Gram faithfulness,
   AHVRPNT intertwining, and P-closure as distinct obligations.
6. Treat A32–A34 as candidate moment-determinacy / rank inputs only after
   deriving the explicit map from their objects to the GP moment sequence.
7. Keep A39–A47 as finite-slope/region inputs; do not infer cofinality or
   universal QQRH from the finite statements.

## 7. Immediate implementation batch

- Add a master endpoint adapter index with source paths and evidence fields.
- Add a source-level import adapter for FDSP2's proved declarations, after
  source-revision reconciliation.
- Add an Apéry theorem adapter only if the Lean 4.18 dependency can be
  isolated or a compatible Lean 4.33 source proof is available.
- Add QQRH provider types with exact finite-slope scopes, not a generic
  `QQRH_all` assumption.
- Keep AHVRPNT / GP Gram intertwining out of the import layer until its
  coefficient spaces and averaging functional are specified.

## 8. Evidence boundary

The master file's 48 declarations are source-level axioms. The repository
contains separate theorem sources and verification records for some entries,
but evidence is source- and revision-specific. This audit does not certify
all 48 endpoints and does not change any endpoint from WX to BX or AX.

No Lean, Lake, kernel audit, local compilation, worker submission, or proof
certification was performed for secondgen.
