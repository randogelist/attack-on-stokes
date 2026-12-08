# FRONTDOOR_SPECIALISATION_1

**Repository:** randogelist/attack-on-stokes  
**Package:** Irrationality-operator  
**Working branch:** main  
**Target:** T3 — FRONTDOOR prime-local resolvent algebraic independence  
**Classification:** B-Tier research target; unproved and not Lean-verified

This directory develops the FRONTDOOR specialization of prime-local resolvent algebraic independence. It is a new research target built over the existing FRONTDOOR parameter space. It does not modify, weaken, or reclassify the certified parent theorem.

## Target

For every \(b\ge2\) and \(0<s<1\), construct an infinite admissible prime set \(\mathcal P_0\), prime-local probability measures \(\nu_p\), and a set \(G_{b,s}\subseteq H_{b,s}\) such that

\[
\mathcal H^s(H_{b,s}\setminus G_{b,s})=0
\]

and

\[
\boxed{
\{\mathscr R_{p,\omega(x)}:p\in\mathcal P_0\}
\text{ is algebraically independent over }\mathbb Q(z)
}
\]

for every \(x\in G_{b,s}\).

The exact theorem and its derivation are in PROOF_SPINE.md.

## Parent theorem

The parent theorem is

~~~lean
NumberTheory.Frontdoor.frontdoor_native
  (b : ℕ) (hb : 2 ≤ b) : NumberTheory.Frontdoor.Statement b
~~~

Its source is ../Frontdoor/ProjectAssembly.lean; its mathematical statement and proof record are ../FRONTDOOR.md and ../FRONTDOOR_SPINE.md.

The parent FRONTDOOR theorem remains unchanged and retains its existing A-Tier evidence.

## Core construction

For an admissible code \(c=(c_0,c_1,\ldots)\), use the exact Lean indexing

\[
q_j=\operatorname{denom}(b,j)=b^{3^{j+1}}+1,
\qquad
a_j(c)=\frac{c_j}{q_{j+1}},
\]

and define

\[
A_c(t)=1+\sum_{j\ge0}a_j(c)t^{j+1}.
\]

For each prime-local probability measure \(\nu_p\) on \([0,1]\), define

\[
C_{p,c}=\int A_c\,d\nu_p,
\qquad
d\nu_{p,c}=\frac{A_c}{C_{p,c}}d\nu_p,
\]

\[
\mathscr R_{p,c}(z)=
\int_0^1\frac{d\nu_{p,c}(t)}{z-t}.
\]

The exact digit-variation formula, finite-block rational dominance argument, scalar-to-function reduction, and critical-Hausdorff transfer are developed in PROOF_SPINE.md.

## Proof-spine files

- PROOF_SPINE.md — exact target and ordered mathematical derivation.
- WX_OBLIGATIONS.md — explicit open research interfaces, with dependency order.
- SOURCE_AUDIT.md — source-supported results, new constructions, and evidence boundaries.

## Arithmetic and spectral source

The starting point is the uploaded paper Zetahyperbolic (3) (1) (1).pdf, especially:

- Theorems 5.1 and 5.2: two-variable Beukers measure and Krein pencil.
- Theorems 6.1 and 6.3: p-adic local pole structure and explicit positive subspace.
- Theorems 6.7 and 6.9: multi-weight Krein and multi-pole extensions.
- Theorem 6.10(2): vanishing quadratic growth of the derivative determinant.
- Section 7: proposed combination of p-adic residue-annihilating subspaces with the positive Krein cone as a future route toward algebraic independence.

The paper does not supply the fixed-prime limiting measures or the covariance-moment rank theorem. These are explicit new obligations, not inherited conclusions.

## AX boundary

Candidate existing inputs are AX_HVR_RESOLVENT, AX_HVR_BERNSTEIN, AX_PRINCIPAL_AHVR, and AX_PRINCIPAL_AHVRPNT. They are abstract endpoint contracts and do not automatically identify a prime-indexed family of measures. Any family-level transport must be proved explicitly.

AX_SOLOBOLO_ODD_ZETA_EQUIVALENCE is a separate odd-zeta Gram input; it is not silently treated as a field of the registered AxiomEndpointBatch.

## Evidence boundary

- This specialization is B-Tier derivation only.
- No algebraic-independence conclusion is currently claimed.
- The original FRONTDOOR theorem is not modified.
- No Lean module or Lake target has been added.
- No worker assignment, Lean compilation, kernel audit, final certification, database admission, or publication is claimed.
- Every WX item remains open until separately proved and evidenced.
