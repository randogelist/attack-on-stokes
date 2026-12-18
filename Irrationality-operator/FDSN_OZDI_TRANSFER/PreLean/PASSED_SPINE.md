# OZDI spine from native Lean work-pass evidence

Branch: main  
Target: FDSN_OZDI_TRANSFER / OZDI  
Mode: PreLean spine  
Date: 2026-12-18  
Status: STRUCTURAL SPINE NATIVE-WORK-PASSED; RH/QQRH ARITHMETIC CLOSURE OPEN

## 1. Evidence rule

This spine distinguishes:
- **PASSED**: included in the exact request-bound native Lean work pass below.
- **SOURCE DONOR**: a declaration exists in a source file, but is not part of that OZDI work-pass target.
- **PREPARED / UNVERIFIED**: added after the passed source commit; not covered by the historical receipt.
- **OPEN**: a mathematical implication not proved by the passed target.

A Lean axiom declaration is an explicit assumption, not a proof of its proposition. A source-level theorem is not counted as passed for this target unless the exact source revision and target are covered by a worker result.

## 2. Exact passed result

Request: ozdi-prelean-e01-20261218-a3  
Worker: leaner-e-01  
Scheduler: randogelist/test  
Run: 50206105782  
Job: 154838983672  
Source repository: randogelist/attack-on-stokes  
Source commit: 82b99157e1c716a4b22440a952f9e3853cae524c  
Package: BKQRH_OZI  
Target: +FDSN_OZDI_TRANSFER.PreLean.AdmissionCheck:leanArts  
Toolchain: Lean 4.33.0  
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d  
Terminal event: FINISHED / build / exit_code=0  
Build: 8768 jobs; AdmissionCheck built successfully.

Axiom reports for:
- minimalRelationBridge_derived
- ozdi_iff_functionalAnnihilation
- ozdi_of_rh_transfer

were exactly:
[propext, Classical.choice, Quot.sound].

No sorryAx or project-specific admitted axiom appeared in those reports.

This is a native work pass for that exact commit, package, target and toolchain. It is not final mathematical certification, database admission, or a proof of RH-to-PFA.

## 3. Passed mathematical spine

Let X_(k,m) = ζ^(m)(2k+3), P ∈ ℚ[X_(k,m)] have finite support, and let Relation(P) := P(X)=0.

Define the evaluated gradient
a_(k,m)(P) = (∂P/∂X_(k,m))(X),
the natural-index coefficient
b_P(n) = Σ_(k,m) a_(k,m)(P) (-log(n+1))^m/(n+1)^(2k+3),
and
H_P(z) = Σ_(n≥0) b_P(n)/(1-z/(n+1)^2).

The passed endpoint is:

    minimalRelationBridge_derived : MinimalRelationBridge

    ozdi_iff_functionalAnnihilation
      : OZDI.Statement ↔ CX01OZDI.FunctionalAnnihilation

    ozdi_of_rh_transfer
      (hTransfer : RHToPFA)
      : ClassicalRH → OZDI.Statement

The structural proof composes these source endpoints:

1. S01: minimal-degree polynomial descent.
2. S02a: coefficient ℓ¹ summability.
3. S02b: natural-index coefficient separation.
4. S04c/S04d and S04_MomentRecovery: scaled square-boundary coefficient recovery.
5. R05: OZDI implies functional annihilation.

The reverse implication uses the P-functional poles at every positive integer square. It does not require a prime-indexed witness.

The exact logical core is:

    OZDI ↔ PFA.

This equivalence is independent of RH.

## 4. Passed conditional RH interface

The passed source defines:

    abbrev ClassicalRH := _root_.RiemannHypothesis

    def RHToPFA : Prop :=
      ClassicalRH → CX01OZDI.FunctionalAnnihilation

and proves:

    ozdi_of_rh_transfer
      (hTransfer : RHToPFA) :
      ClassicalRH → OZDI.Statement

Thus the conditional receiver is passed, but the provider is not.

The sole unresolved implication in this structural package is:

    RH  ?→  PFA.

Since OZDI ↔ PFA is already passed, this is equivalent in strength to the remaining RH-to-OZDI goal. It must not be hidden as an axiom or described as a consequence of the completed-zeta functional equation alone.

## 5. Analytical and arithmetic input branches

The intended two-interface organization is:

### Analytical interface

    RH
      → principal completed-zeta response
      → principal AHVR resolvent
      → prime-power moment reconstruction.

The repository contains the principal witness source theorem
AHVR.principal_character_ahvr in the AHVR-4330 cutout. It is a source donor outside the passed OZDI package. Its import, exact theorem dependencies, and integration into the OZDI target have not been covered by the OZDI work-pass receipt.

### Cofinal angular-scale interface

Define the actual wedge predicate:

    QQRH(m) :=
      ∀ s, 0 < Re s < 1,
      |Im s| < m |Re s - 1/2| → ζ(s) ≠ 0.

The intended cofinal input is:

    CofinalQQRH :=
      ∀ M > 0, ∃ m ≥ M, QQRH(m).

A selected sequence can then be obtained by choice:

    m_n ≥ n+1,  QQRH(m_n).

Important logical calibration: the repository's QQRH identification records
RiemannHypothesis ↔ CofinalSlopeQQRH. Therefore RH and cofinal QQRH are two interfaces/representations of the same zero-location content, not independent sources of extra logical strength. Their different analytic and scale roles may still be useful in the construction, but the same information must not be counted twice.

## 6. AX register mapping and evidence status

The user's uploaded master.txt is an AX register. The relevant entries are:

| AX | Statement | Role in this spine | Evidence for this OZDI target |
|---|---|---|---|
| A05 | RH iff theta zeros nonpositive | Analytic zero-set interface | Register/source donor; not in passed OZDI target |
| A06 | FDSP₂ hypertranscendence | Deformed analytic independence | Source theorem donor; not in passed OZDI target |
| A10 | Joint right-half-plane germ independence | Germ receiver | Source theorem donor; not in passed OZDI target |
| A11 | Ordinary shifted derivative germ independence | Optional alternative receiver | Source theorem donor; not in passed OZDI target |
| A16 | von Mangoldt divisor identity | Arithmetic coefficient identity | AX declaration in uploaded register; not in passed OZDI target |
| A39 | QQRH(2) | Finite angular coverage | AX input; not in passed OZDI target |
| A40 | QQRH(10) | Finite angular coverage | AX input; not in passed OZDI target |
| A41 | QQRH(11) | Finite angular coverage | AX input; not in passed OZDI target |
| A42 | QQRH(m), 1≤m and m²<122 | Bounded slope coverage | AX input; not cofinal |
| A43-A45 | Angular profile monotonicity/positivity | Potential QQRH derivation | Not currently consumed |
| A46 | RHMaster.QQRH(13) | Additional finite angular coverage | AX input; preserve source namespace |
| A47 | Angular slope nonnegativity | Potential angular extension | Not currently consumed |
| A48 | Factorial product lower bound | Potential arithmetic growth | Not currently consumed |

The new files
- PreLean/Spine/SelectedAXInputs.lean
- PreLean/Spine/FDSP2Inputs.lean
- PreLean/AX_main.lean

were added after source commit 82b99157e1c716a4b22440a952f9e3853cae524c. They are PREPARED / UNVERIFIED and are not covered by the passed result. The copied AX declarations remain assumptions; they are not converted into proved theorems by inclusion.

The explicit cofinal QQRH assumption ax_cofinal_qqrh is an additional user-authorized input, not one of A39-A42 or A46. It too is PREPARED / UNVERIFIED in the new source and is not part of the old native pass.

## 7. Correct combined closure target

The intended two-interface closure target is:

    RH                 (analytical interface)
    ∧ CofinalQQRH      (cofinal scale interface)
    ∧ AX_selected
      → PFA
      → OZDI.

This is a target specification, not a passed theorem. Since RH and cofinal QQRH are equivalent in the repository's identification package, the proof must use cofinality to extract a concrete scale-dependent estimate or separation statement that is not already contained in merely restating RH.

The exact open bridge is:

    RH + CofinalQQRH + AX_selected  ?→  PFA.

Its output must be the relation-sensitive statement:
P(X)=0 → H_P ≡ 0.

Generic prime number theorem estimates, zero location, AHVR positivity, or tensor density alone do not establish this implication.

## 8. Lean module spine to preserve

The passed core remains unchanged:

    PreLean/
      main.lean
      Spine/
        StructuralEquivalence.lean
        RHInterface.lean
      AdmissionCheck.lean

The new opt-in AX layer remains separate:

    PreLean/
      AX_main.lean
      Spine/
        SelectedAXInputs.lean
        FDSP2Inputs.lean

Recommended future organization, after source/API inspection:

    PreLean/
      Spine/
        Passed/
          StructuralEquivalence.lean
          RHInterface.lean
        Inputs/
          SelectedAXInputs.lean
          FDSP2Inputs.lean
          PrincipalAHVR.lean
          CofinalQQRH.lean
        Bridges/
          RHPrincipalAHVR.lean
          CofinalScaleArithmetic.lean
          ArithmeticToPAdmission.lean
        Capstone/
          RH_CofinalQQRH_to_OZDI.lean

Do not move or rewrite the passed modules merely for naming. The proposed directories are a future organizational map, not already-created or compiled modules.

## 9. Next native assignment

Before compiling the expanded AX root:

1. Check the exact source imports for A05, A16, A39-A46 and the AHVR principal witness.
2. Prefer importing the registered source declarations over duplicating axioms with locally reconstructed types.
3. Keep the new cofinal QQRH input explicitly named and separate from finite slope AXs.
4. Build the opt-in AX_main.lean target on the authorized native Leaner worker using the pinned Lean 4.33.0 environment and compatible cache.
5. Run #print axioms on every new capstone and input bundle.
6. Verify that RH, cofinal QQRH and selected AX inputs are exposed as explicit assumptions, while RHToPFA is not silently supplied.
7. Do not promote the new spine to PASSED until a request-bound FINISHED worker result is returned for its exact source commit and target.

## 10. Final evidence classification

- PASSED: OZDI ↔ PFA structural PreLean target, exact historical source commit and worker receipt above.
- PASSED: conditional receiver RHToPFA → (RH → OZDI), with RHToPFA explicit.
- SOURCE DONOR: principal AHVR theorem and FDSP₂ ordinary/germ theorem sources.
- PREPARED / UNVERIFIED: selected AX bundle, cofinal QQRH input, FDSP₂ adapters and AX_main.lean.
- OPEN: relation-sensitive RH/cofinal-QQRH-to-PFA arithmetic closure.
- NOT ESTABLISHED: unconditional OZDI.

No Lean execution is claimed by this document.

Remaining WX endpoints: 1


## 11. New requested PreLean capstone: RH + cofinal QQRH -> OZDI

Prepared module:
  PreLean/RH_CofinalQQRH_To_OZDI.lean

Target:
  (ClassicalRH ∧ CofinalQQRH) -> OZDI.Statement,
  routed through the passed equivalence OZDI.Statement ↔ FunctionalAnnihilation.

The explicit open provider is:
  RHAndCofinalQQRHToPFA :=
    ∀ hRH, CofinalQQRH -> FiniteArithmeticAX -> FunctionalAnnihilation.

The capstone theorem consumes that provider and applies the passed
P-functional receiver. No PFA axiom or sorry is introduced.

Inputs:
- cx_classicalRH: explicit classical RH CX;
- cx_cofinal_qqrh: separately authorized cofinal QQRH CX;
- finiteArithmeticAX_available: A39-A42, A46 and A16 mirror inputs;
- cofinalQQRHSlope n: selected sequence with n+1 ≤ m_n and QQRH(m_n).

The selected finite AX bundle and cofinal CX are new assumptions and are
not part of the historical native work-pass source commit.

The repository's RemoteQQRH interface records RH ↔ cofinal-slope QQRH.
Therefore the two assumptions are two interfaces to the same zero-location
content. The cofinal branch must yield an explicit scale-dependent
arithmetic estimate; it cannot be counted as logically independent RH
information.

Lake opt-in globs were extended for:
- AX_main;
- SelectedAXInputs;
- FDSP2Inputs and their declared donor modules;
- RH_CofinalQQRH_To_OZDI.

New source and Lake changes are PREPARED / UNVERIFIED. No native build
or worker request has been made for this exact source revision.

The only mathematical WX remains:
  (RH ∧ cofinal QQRH ∧ selected finite AX) -> PFA.

Remaining WX endpoints: 1

## 12. CORRECTION: RH and cofinal QQRH are equivalent interfaces

The earlier selected-input record treated cx_cofinal_qqrh as a second independent assumption. This is superseded by the exact pinned source theorem:

    RHMaster.rh_iff_cofinalSlopeQQRH :
      _root_.RiemannHypothesis ↔ RHMaster.CofinalSlopeQQRH.

RemoteQQRH source pin: randogelist/QUASIQUASI-RIEMANN-HYPOTHESIS@ae2d1401c94fa8d4c3c2d178d8a2965df0010718. Its packet receipt is LeanCutout/CompilePackets/RemoteQQRH/verification.json. The opt-in library RemoteQQRH is registered in BKQRH_OZI/lakefile.toml and includes the 110 source modules in the packet manifest.

SelectedAXInputs.lean now imports the canonical QQRH and RHMaster declarations. A39-A42 and A46 are theorem aliases to the packet's proved slope results; A16 is derived from Mathlib. CofinalQQRH and cofinalQQRHSlope are derived from classical RH. Only cx_classicalRH remains a standing CX in this input selection.

The corrected framework parent uses the already assembled natural-index structural receiver OZDI ↔ FunctionalAnnihilation. Its missing theorem is RH + derived cofinal QQRH -> FunctionalAnnihilation. Cofinal QQRH is an explicit scale representation for the proof, not an independent source of logical strength.

The FDSP2 twisted-prime-row and AHVR moment modules are retained as exploratory research files but removed from the core framework root and core Lake globs. They are not required to apply the natural-index P-functional receiver. The earlier von-Mangoldt moment route only sees prime-power coefficients and does not, without an additional bridge, establish vanishing of every natural-index P-functional coefficient.

Current source changes are PREPARED / UNVERIFIED. The historical structural-equivalence native receipt remains bound to its exact earlier source commit and does not certify the expanded RemoteQQRH-integrated target.