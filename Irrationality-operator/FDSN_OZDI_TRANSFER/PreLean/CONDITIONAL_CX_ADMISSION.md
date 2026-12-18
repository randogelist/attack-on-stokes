# Conditional P-Admission Arithmetic Closure — CX admission register

**Target:** \`P_ADMISSION_ARITHMETIC_CLOSURE\`  
**Package:** \`BKQRH_OZI\`  
**Library:** \`FDSN_OZDI_TRANSFER_PreLean\`  
**Toolchain:** Lean 4.33.0  
**Status:** source prepared; native CI result pending.

## 1. Purpose

The remaining RH-to-PFA theorem is represented by explicit CX inputs.
The downstream coefficient-recovery and finite prime-separation steps
are derived from existing Lean source theorems rather than postulated.

The conditional theorem is a kernel-checkable composition if the exact
source imports elaborate. It does not prove the CX inputs.

## 2. Concrete moment family

The target no longer quantifies over an arbitrary \`PrincipalMomentFamily\`.
It fixes the canonical logarithmic von-Mangoldt moment family:
\[
M_r(s)=\sum_{n\ge0}
  \operatorname{LSeries.term}
  \bigl(n\mapsto(\log n)^r\Lambda(n)\bigr)(s,n).
\]

The corresponding \`canonicalPrincipalMomentData\` is defined in
\`AHVRMomentAdapter.lean\`. Its finite P-gradient transform is
reconstructed as the von-Mangoldt Dirichlet transform using:
- the derived single-row L-series term identity;
- the predecessor coefficient identity;
- finite Fubini from the derived logarithmic moment summability.

The current canonical object is the ordinary von-Mangoldt Dirichlet
moment family. Its identification with the external AHVRPNT principal
spectral moment/zero-counting reconstruction remains a separate source
integration obligation; this CI target does not claim that identification.

## 3. Remaining explicit CX inputs

### CX-PFA-01 — relation-sensitive canonical moment annihilation

\`cx_cofinalQQRH_to_canonical_moment_annihilation\` supplies:
\[
\forall h_{\rm RH},\ \mathrm{CofinalQQRH},\
\mathrm{FiniteArithmeticAX},\ P,\ P(Z)=0,\ s:
\quad \mathcal M_P(s)=0.
\]

This is the principal unresolved RH/cofinal-scale-to-P-admission
implication. It is the central mathematical remainder.

### CX-PFA-02 — OZDI prime-row linear independence

\`cx_ozdi_prime_rows_independent\` supplies:
\[
\operatorname{LI}_{\mathbb C}
\left\{
p\mapsto
\frac{(-\log p)^m}{p^{2k+3}}
\right\}_{(k,m)\in\mathbb N^2}
\quad (p\text{ prime}).
\]

This is the exact FDSN prime-row receiver interface. The source theorem
\`exists_prime_nonzero_gradient_row\` converts a nonzero evaluated
gradient into a prime with nonzero row pairing.

The broad \`PrimeCoefficientSeparation\` proposition is now derived from
this row-independence input; it is no longer a separate axiom.

## 4. Derived coefficient recovery

The previous CX-PFA-02 moment-to-prime coefficient recovery has been
removed. For the canonical moment family it follows from:
1. \`canonicalMomentReconstruction\`, derived from the finite moment
   interchange and exact L-series term identities;
2. \`dirichletCoeff_zero_of_relation_moment_admission\`, using Mathlib's
   uniqueness theorem for convergent L-series;
3. nonvanishing of \`vonMangoldt(p)=log(p)\` at primes.

Thus:
\[
\mathcal M_P(s)\equiv0\quad(\Re s>1)
\Longrightarrow
\operatorname{coefficient}(P,p-1)=0
\quad\text{for every prime }p.
\]

No separate recovery axiom is needed.

## 5. Derived finite prime separation

Given CX-PFA-02 and prime coefficient vanishing, the existing
\`exists_prime_nonzero_gradient_row\` theorem gives a contradiction
whenever any evaluated gradient coordinate is nonzero. Therefore
\[
\left(\forall p\text{ prime},\
\operatorname{coefficient}(P,p-1)=0\right)
\Longrightarrow
\nabla P(Z)=0.
\]

This is a derived theorem
\`prime_coefficient_separation_of_prime_rows\`, not an axiom.

## 6. Conditional composition

The selected inputs are:
- existing \`cx_classicalRH\`;
- derived cofinal QQRH through the pinned
  \`RHMaster.rh_iff_cofinalSlopeQQRH\`;
- derived \`finiteArithmeticAX_available\`;
- CX-PFA-01;
- CX-PFA-02.

The conditional chain is:
\[
\mathrm{RH}
\to\mathrm{CofinalQQRH}
\to\mathcal M_P\equiv0
\to\text{prime coefficient vanishing}
\to\nabla P(Z)=0
\to\mathrm{PFA}
\to\mathrm{OZDI}.
\]

The named capstone is
\`P_ADMISSION_ARITHMETIC_CLOSURE_of_selected_CX\`, with output
\`FunctionalAnnihilation\`. The existing structural equivalence supplies
the numerical OZDI receiver.

## 7. CI target and axiom audit

Native target:
\`\`\`
+FDSN_OZDI_TRANSFER.PreLean.Framework.ConditionalAdmissionCheck:leanArts
\`\`\`

The check module audits:
- canonical moment reconstruction;
- canonical moment-to-prime recovery;
- prime separation from the row-independence hypothesis;
- selected PFA and OZDI capstones.

Expected project-specific assumptions in the selected capstone:
1. \`cx_classicalRH\`;
2. \`cx_cofinalQQRH_to_canonical_moment_annihilation\`;
3. \`cx_ozdi_prime_rows_independent\`.

Standard Lean axioms may also appear. The native \`#print axioms\` output
must confirm that there is no \`sorryAx\`, hidden admission, or unexpected
project-specific axiom.

A successful native build verifies the conditional composition and
assumption boundary. It does not establish the truth of either CX or
unconditional OZDI.

## 8. Remaining mathematical obligations

- CX-PFA-01 remains the relation-sensitive RH-to-moment-annihilation
  conjecture.
- CX-PFA-02 remains the FDSN prime-row linear-independence input.
- The canonical von-Mangoldt moment family has not yet been identified
  with the external AHVRPNT principal spectral reconstruction.
- The actual native CI result is pending.

The unconditional implication RH -> PFA remains open. No CX is promoted
to BX or AX by this conditional formalization.
