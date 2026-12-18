# PreLean target: (RH ∧ cofinal QQRH) → OZDI through P-functional

Branch: main  
Target: FDSN_OZDI_TRANSFER / OZDI  
Mode: PreLean  
Status: PREPARED_UNCOMPILED  
Default target: unchanged

## 1. Requested theorem

Target statement:

\[
(\mathrm{RH}\land\mathrm{CofinalQQRH})\Longrightarrow\mathrm{OZDI}.
\]

The proof is routed through the already native-work-passed structural receiver:

\[
\mathrm{OZDI}\iff\mathrm{PFA},
\]

where PFA is the canonical P-functional annihilation endpoint.

For a finite-support rational polynomial \(P\), write
\[
X_{k,m}=\zeta^{(m)}(2k+3),\quad
a_{k,m}(P)=\left(\partial_{k,m}P\right)(X),
\]
\[
b_P(n)=\sum_{k,m}a_{k,m}(P)
\frac{(-\log(n+1))^m}{(n+1)^{2k+3}},
\quad
H_P(z)=\sum_{n\geq0}\frac{b_P(n)}{1-z/(n+1)^2}.
\]

The open bridge must establish:
\[
P(X)=0\Longrightarrow H_P\equiv0.
\]

The passed structural theorem then converts PFA to OZDI.

## 2. Inputs

### CX: classical RH

The source uses the literal Mathlib proposition:
_root_.RiemannHypothesis.

The prepared adapter is SelectedAX.cx_classicalRH.

### CX: cofinal QQRH

The user-authorized cofinal input is:
\[
\forall M>0,\quad\exists m\ge M:\operatorname{QQRH}(m).
\]

It is registered separately as cx_cofinal_qqrh. It is not one of A39-A48 and is not inferred from their finite slope statements.

A selected sequence is constructed:
\[
m_n=\operatorname{cofinalQQRHSlope}(n),\qquad
n+1\le m_n,\qquad \operatorname{QQRH}(m_n).
\]

This sequence is obtained by classical choice from the explicit cofinal CX.

The local QQRHAt predicate in the current adapter is a type-shaped copy of the actual-zeta wedge:
\[
0<\Re s<1,\quad
|\Im s|<m|\Re s-\tfrac12|
\Longrightarrow \zeta(s)\ne0.
\]
Exact source-type integration with the RemoteQQRH package remains a PreLean integration check.

### Selected finite AX support

FiniteArithmeticAX and finiteArithmeticAX_available collect the currently relevant master-register inputs:
- A39: QQRH(2);
- A40: QQRH(10);
- A41: QQRH(11);
- A42: QQRH(m) for \(1\le m\) and \(m^2<122\);
- A46: AngularMaster.QQRH(13), kept as a separate predicate;
- A16: von Mangoldt divisor identity.

A46's source predicate is intentionally not silently identified with the local QQRH predicate.

A43-A45, A47 and A48 are recorded as available donor candidates but are not consumed by this first closure interface. They should be added only when a specific theorem in the scale-to-arithmetic derivation uses them.

### FDSP₂ donors

A06/A10/A11 are attached through Spine/FDSP2Inputs.lean as source theorem adapters. They are germ-level inputs, not numerical OZDI at the Apéry point and not substitutes for P-admission.

### Principal AHVR

AHVR.principal_character_ahvr remains an existing source theorem donor. Its external AHVR-4330 package is not yet attached to this Lake target. No replacement axiom has been invented.

## 3. Exact PreLean bridge

New module:
PreLean/RH_CofinalQQRH_To_OZDI.lean

It defines the sole open provider:

    def RHAndCofinalQQRHToPFA : Prop :=
      ∀ (hRH : ClassicalRH),
        CofinalQQRH →
        FiniteArithmeticAX →
        CX01OZDI.FunctionalAnnihilation

It then defines the conditional capstone:

    theorem ozdi_of_rh_and_cofinal_qqrh
        (hRH : ClassicalRH)
        (hCofinal : CofinalQQRH)
        (hTransfer : RHAndCofinalQQRHToPFA) :
        _root_.OZDI.Statement

The proof body applies the already passed theorem
ozdi_iff_functionalAnnihilation to the PFA output of hTransfer.

The selected-input convenience theorem uses:
- cx_classicalRH;
- cx_cofinal_qqrh;
- finiteArithmeticAX_available.

No sorry, admit, or hidden PFA axiom is introduced.

Important: the capstone is conditional on the explicit provider. The provider is the remaining arithmetic closure obligation, not a proved theorem.

## 4. Logical calibration

The repository's RemoteQQRH source records:
\[
\mathrm{RH}\iff\mathrm{CofinalSlopeQQRH}.
\]

Therefore RH and cofinal QQRH are two interfaces to the same zero-location content, not independent sources of logical strength. The proof must use the selected cofinal sequence to extract a concrete scale-dependent arithmetic estimate; merely restating cofinal zero-freeness does not close PFA.

The intended split is:
- RH: analytical/spectral interface;
- cofinal QQRH: explicit unbounded scale interface;
- selected AX: finite angular and von-Mangoldt identities;
- P-functional: relation-sensitive receiver.

The mathematical obligation is to derive PFA from these inputs without assuming a proposition equivalent to PFA or OZDI.

## 5. Passed dependencies

The exact passed dependency is:
- request ozdi-prelean-e01-20261218-a3;
- source commit 82b99157e1c716a4b22440a952f9e3853cae524c;
- worker leaner-e-01;
- run 50206105782, job 154838983672;
- target +FDSN_OZDI_TRANSFER.PreLean.AdmissionCheck:leanArts;
- Lean 4.33.0;
- exit code 0;
- axiom reports exactly [propext, Classical.choice, Quot.sound].

It covers:
- minimalRelationBridge_derived;
- ozdi_iff_functionalAnnihilation;
- ozdi_of_rh_transfer with RHToPFA explicit.

It does not cover the AX additions or this new combined target.

## 6. Module spine

Passed core, unchanged:
- PreLean/main.lean
- PreLean/Spine/StructuralEquivalence.lean
- PreLean/Spine/RHInterface.lean
- PreLean/AdmissionCheck.lean

Prepared inputs:
- PreLean/Spine/SelectedAXInputs.lean
- PreLean/Spine/FDSP2Inputs.lean
- PreLean/AX_main.lean

New requested capstone:
- PreLean/RH_CofinalQQRH_To_OZDI.lean

Lake registration:
- opt-in library FDSN_OZDI_TRANSFER_PreLean;
- default target unchanged;
- the new root and input modules are added to its explicit globs.

## 7. PreLean checks still required

Before any native worker request:
1. Check the Lake TOML parses and all new globs resolve.
2. Check FDSP2_HYPERTRANSCENDENCE and FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled resolve in this package.
3. Reconcile local QQRHAt with the exact AngularMaster.QQRH/_root_.QQRH source type.
4. Reconcile A16/A39-A46 with their canonical Conjecturized.* declarations rather than leaving duplicate mirror axioms in the final integration.
5. Attach the actual principal AHVR source package if its theorem is used by the next bridge.
6. Build the new capstone on the authorized native Leaner worker, then inspect every #print axioms report.
7. Keep RHAndCofinalQQRHToPFA explicit until a mathematical derivation is supplied.

No Lean execution or worker submission is claimed here.

## 8. Evidence classification

- PASSED: OZDI ↔ PFA and the conditional RH receiver, exact historical source revision only.
- PREPARED / UNVERIFIED: selected AX inputs, cofinal QQRH CX, FDSP₂ adapters, Lake globs, new capstone.
- SOURCE DONOR: principal AHVR theorem and RemoteQQRH equivalence.
- OPEN: (RH ∧ cofinal QQRH ∧ selected finite AX) → PFA.
- NOT ESTABLISHED: unconditional OZDI.

Remaining WX endpoints: 1

## 9. CORRECTION: canonical RH/cofinal-QQRH source attachment

The earlier sections treated cofinal QQRH as a separate user-authorized CX and described a local wedge predicate awaiting source reconciliation. Both points are superseded.

The exact pinned RemoteQQRH source now provides the canonical predicate and theorem:

    RHMaster.rh_iff_cofinalSlopeQQRH :
      _root_.RiemannHypothesis ↔ RHMaster.CofinalSlopeQQRH.

Source pin: randogelist/QUASIQUASI-RIEMANN-HYPOTHESIS@ae2d1401c94fa8d4c3c2d178d8a2965df0010718. The packet's source manifest lists 110 modules, and its native receipt is in LeanCutout/CompilePackets/RemoteQQRH/verification.json. BKQRH_OZI/lakefile.toml now registers these modules as the opt-in RemoteQQRH library.

SelectedAXInputs.lean uses AngularMaster.QQRH directly. The finite slope entries A39-A42 and A46 are theorem aliases to the packet's source results. A16 is derived from Mathlib. CofinalQQRH and the selected unbounded slope sequence are derived from classical RH. The only remaining standing CX in the selected input bundle is classical RH.

The corrected parent source is Framework/AnalyticalArithmeticClosure.lean. It targets RH/cofinal-QQRH -> FunctionalAnnihilation, then applies the existing natural-index structural equivalence OZDI ↔ PFA. It does not depend on the speculative FDSP2 twisted-prime-row or AHVR moment coefficient route.

The mathematical WX remains the relation-sensitive RH-to-PFA theorem. The equivalence RH ↔ cofinal QQRH does not prove PFA; it only identifies the analytical and scale interfaces.