# Conditional P-Admission Arithmetic Closure — CX admission register

**Target:** \`P_ADMISSION_ARITHMETIC_CLOSURE\`  
**Package:** \`BKQRH_OZI\`  
**Library:** \`FDSN_OZDI_TRANSFER_PreLean\`  
**Toolchain:** Lean 4.33.0  
**Status:** source prepared; native CI result pending.

## 1. Concrete moment family

The target fixes the canonical logarithmic von-Mangoldt moment family:
\[
M_r(s)=\sum_{n\ge0}
  \operatorname{LSeries.term}
  \bigl(n\mapsto(\log n)^r\Lambda(n)\bigr)(s,n).
\]
Its finite P-gradient transform is reconstructed as the von-Mangoldt
Dirichlet transform using the derived single-row term identity,
predecessor coefficient identity and finite Fubini.

This is the ordinary arithmetic moment family. Its identification with
the external AHVRPNT principal spectral moment/zero-counting reconstruction
remains a separate source-integration obligation.

## 2. Two remaining CX inputs

### CX-PFA-01 — relation-sensitive canonical moment annihilation

\`cx_cofinalQQRH_to_canonical_moment_annihilation\` supplies the statement
that classical RH, its cofinal QQRH representation and the finite
arithmetic AX package force every numerical relation's canonical
P-gradient moment transform to vanish.

This is the main unresolved analytical P-admission implication.

### CX-PFA-02 — OZDI prime-row linear independence

\`cx_ozdi_prime_rows_independent\` supplies:
\[
\operatorname{LI}_{\mathbb C}
\left\{
p\mapsto\frac{(-\log p)^m}{p^{2k+3}}
\right\}_{(k,m)\in\mathbb N^2}
\quad (p\text{ prime}).
\]

The source theorem \`exists_prime_nonzero_gradient_row\` converts a
nonzero finite evaluated gradient into a prime with nonzero row pairing.

## 3. Derived moment-to-prime coefficient recovery

For the canonical moment family, recovery is not a CX. It follows from:
1. \`canonicalMomentReconstruction\`, derived from the exact L-series term
   identities and finite interchange;
2. \`dirichletCoeff_zero_of_relation_moment_admission\`, using Mathlib's
   uniqueness theorem for convergent L-series;
3. nonvanishing of \`vonMangoldt(p)=log(p)\` at primes.

Thus moment-transform annihilation on the convergence half-plane gives
\[
\operatorname{coefficient}(P,p-1)=0
\quad\text{for every prime }p.
\]

## 4. Correct minimal-relation receiver

A previous draft attempted to infer that every relation polynomial has
zero evaluated gradient from prime coefficient vanishing. That is
overstrong and generally false: if \(P\) is a relation, then \(P^2\)
is also a relation and its evaluated gradient vanishes automatically.

The receiver is now corrected:

1. Assume \`OZDI.Statement\` fails.
2. Use \`minimalRelationBridge_derived\` to obtain a nonzero minimal
   relation \(P\) with \(\nabla P(Z)\ne0\).
3. Apply CX-PFA-01 and the derived moment-to-prime recovery to obtain
   \`coefficient(P,p-1)=0\` for every prime.
4. Apply CX-PFA-02 through
   \`exists_prime_nonzero_gradient_row\` to find a prime whose gradient
   row pairing is nonzero.
5. Use \`coefficient_at_prime_predecessor\` to identify that pairing
   with the same coefficient, a contradiction.

This proves OZDI conditionally. The existing
\`ozdi_iff_functionalAnnihilation\` then supplies P-functional
annihilation. No arbitrary-relation gradient-separation axiom is used.

## 5. Conditional chain

\[
\mathrm{RH}
\to\mathrm{CofinalQQRH}
\to\mathcal M_P\equiv0
\to\text{prime coefficient vanishing}
\to\text{contradiction for a minimal relation}
\to\mathrm{OZDI}
\leftrightarrow\mathrm{PFA}.
\]

The selected capstone is
\`P_ADMISSION_ARITHMETIC_CLOSURE_of_selected_CX\`.
Its project-specific assumptions are the existing classical RH CX and
the two named remainders CX-PFA-01 and CX-PFA-02.

## 6. CI target and audit

\`\`\`
+FDSN_OZDI_TRANSFER.PreLean.Framework.ConditionalAdmissionCheck:leanArts
\`\`\`

The check module audits canonical moment reconstruction, derived
coefficient recovery, the minimal-relation OZDI receiver, PFA and the
selected OZDI capstone with \`#check\` and \`#print axioms\`.

A successful native build checks this conditional composition and its
axiom boundary. It does not establish the truth of either CX or
unconditional OZDI.

## 7. Remaining scope

- CX-PFA-01: relation-sensitive RH/cofinal-QQRH moment annihilation.
- CX-PFA-02: prime-row linear independence.
- Identification of the ordinary canonical von-Mangoldt moments with
  the external AHVRPNT principal spectral reconstruction.
- Native CI compilation and axiom-audit output.

The unconditional implication RH -> PFA remains open. No CX is promoted
to BX or AX by this conditional formalization.
