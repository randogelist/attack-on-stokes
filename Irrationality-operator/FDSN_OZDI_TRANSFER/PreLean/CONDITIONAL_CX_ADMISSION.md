# Conditional P-Admission Arithmetic Closure — CX admission register

**Target:** \`P_ADMISSION_ARITHMETIC_CLOSURE\`  
**Package:** \`BKQRH_OZI\`  
**Library:** \`FDSN_OZDI_TRANSFER_PreLean\`  
**Toolchain:** Lean 4.33.0  
**Status:** source prepared; native CI result pending.

## 1. Purpose

The remaining RH/cofinal-QQRH-to-PFA theorem is not represented as a
proved theorem. Its exact unresolved mathematical content is divided into
three separately named CX assumptions. A conditional theorem composes
those assumptions with the already prepared prime-power admission and
OZDI/PFA receiver.

This makes the Lean target suitable for checking the formal interfaces,
the composition, and the exact axiom dependency list. It does not prove
the CX assumptions.

## 2. Existing inputs reused

- \`cx_classicalRH\`: the existing explicit classical RH CX.
- \`cofinalQQRH_of_RH\`: cofinal QQRH derived from the pinned
  \`RHMaster.rh_iff_cofinalSlopeQQRH\` equivalence.
- \`finiteArithmeticAX_available\`: finite slope and von-Mangoldt
  inputs derived from the pinned RemoteQQRH source and Mathlib.
- \`ozdi_iff_functionalAnnihilation\`: the existing structural receiver.

RH and cofinal QQRH are not counted as independent assumptions.

## 3. Three explicit remainder CXs

### CX-PFA-01 — relation-sensitive moment annihilation

\`cx_cofinalQQRH_to_moment_annihilation M\` supplies:
\[
\forall h_{\rm RH},\ \mathrm{CofinalQQRH},\
\mathrm{FiniteArithmeticAX},\ P,\ P(Z)=0,\ \Re s>1:
\quad \mathcal M_P(s)=0.
\]

This is the principal unresolved analytic/arithmetic P-admission implication.

### CX-PFA-02 — moment-to-prime coefficient recovery

\`cx_moment_annihilation_to_prime_coefficients M\` supplies:
\[
\mathcal M_P(s)\equiv0
\Longrightarrow
\forall q\in\mathbb P,\quad
\operatorname{coefficient}(P,q-1)=0.
\]

This is the Dirichlet uniqueness / prime-power recovery interface.

### CX-PFA-03 — finite-support prime coefficient separation

\`cx_prime_coefficient_separation\` supplies:
\[
\left(\forall q\in\mathbb P,\
\operatorname{coefficient}(P,q-1)=0\right)
\Longrightarrow
\forall i,\ \operatorname{gradient}(P,i)=0.
\]

This is the finite-support arithmetic row-separation interface.

All three are declared as axioms in the isolated module
\`Framework/CXArithmeticRemainders.lean\`. They are explicitly conjectural.

## 4. Derived conditional chain

The source theorem \`pfa_of_cofinal_prime_power_control\` composes the
three interfaces to obtain:
\[
\mathrm{RH}\land\mathrm{CofinalQQRH}
\land\mathrm{FiniteArithmeticAX}
\Longrightarrow\mathrm{PFA}.
\]

The named capstone is:
\[
\boxed{
\texttt{P\_ADMISSION\_ARITHMETIC\_CLOSURE\_of\_selected\_CX}
}
\]
and its output is \`FunctionalAnnihilation\`. The existing structural
equivalence then yields \`OZDI.Statement\`.

The selected theorem consumes the existing \`cx_classicalRH\` plus the
three remainder CXs. Cofinal QQRH is derived from RH; it is not a fourth
remainder axiom.

## 5. CI target and audit

Native target:
\`\`\`
+FDSN_OZDI_TRANSFER.PreLean.Framework.ConditionalAdmissionCheck:leanArts
\`\`\`

The check module runs \`#check\` and \`#print axioms\` on:
- the three CX declarations;
- the explicit-parameter PFA and OZDI theorems;
- the selected-CX PFA and OZDI theorems;
- the named \`P_ADMISSION_ARITHMETIC_CLOSURE\` capstone.

Expected project-specific assumptions in the selected capstone are:
1. \`cx_classicalRH\`;
2. \`cx_cofinalQQRH_to_moment_annihilation\`;
3. \`cx_moment_annihilation_to_prime_coefficients\`;
4. \`cx_prime_coefficient_separation\`.

Standard Lean axioms may also appear. The native output must be inspected
to confirm that no unapproved axiom, \`sorryAx\`, or hidden admission occurs.

A successful CI build establishes that the conditional theorem and its
explicit assumptions elaborate and kernel-check. It does not establish
the truth of any CX or unconditional OZDI.

## 6. Unconditional remainder remains open

The original theorem
\[
\mathrm{RH}\Longrightarrow\mathrm{PFA}
\]
remains open without CX-PFA-01 through CX-PFA-03. The three CX assumptions
are not promoted to BX or AX. This branch is a conditional formal closure
only.

No native worker result is claimed until a request-bound FINISHED result
and the actual compiler diagnostics are available.
