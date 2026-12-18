# C4 — PAdmissionNode PreLean specification

**Candidate target:** \`+PreLean.Spine.Admission.PAdmissionNode:leanArts\`  
**Package:** \`secondgen\`  
**Gate:** do not submit until the current C0 foundation and the C1/C3 dependencies have FINISHED successfully on the authorized native worker.  
**Status:** source-level dependency audit complete; constructive theorem not yet implemented.

## 1. Dependency closure

The current module imports exactly:
- \`PreLean.Spine.Admission.PFunctional\`
- \`PreLean.Spine.Arithmetic.GPFiniteGram\`

These are both members of the default \`SecondgenPreLean\` library. The direct imports are therefore contained in the first-wave foundation.

The Lake package isolates this module in the opt-in \`SecondgenAdmissionNode\` library. The C4 module-level target is:
\`\`\`
+PreLean.Spine.Admission.PAdmissionNode:leanArts
\`\`\`

This checks the module's transitive import closure without forcing the FDSP adapter library.

## 2. Current structure: what it actually guarantees

The current \`PAdmissionNode\` stores:
- a finite coordinate set;
- a polynomial and proof of arithmetic relation;
- finite support;
- a tangent;
- a cutoff and coefficient family;
- a strict-positivity witness for \`gramQuadratic\`;
- a Riesz coefficient function;
- an explicit P-functional/Gram-pairing equality.

The projection theorem \`admittedPFunctional_eq_gramPairing\` simply returns
the supplied equality field. It does not derive that equality from the
positive Gram form, and it does not calculate the Riesz coefficients.

This is a valid witness-carrying interface, but not yet a constructive
admission theorem.

## 3. Exact next mathematical construction

For a finite set \(I\), define the real matrix
\[
K_{ij}^{(M)}=\sum_{n<M}w_n\phi_i(n)\phi_j(n).
\]
The feature expansion to formalize is
\[
\sum_{i,j\in I}c_i c_j K_{ij}^{(M)}
=
\sum_{n<M}w_n\left(\sum_{i\in I}c_i\phi_i(n)\right)^2.
\]
Once strict positivity is supplied for all nonzero vectors supported on
\(I\), the finite matrix is positive definite and hence invertible.

For \(g_i=(\partial_iP)(Z)\), define
\[
r=(K_I^{(M)})^{-1}g.
\]
Then \(K_I^{(M)}r=g\), and symmetry gives the complex-bilinear identity
\[
r^T K_I^{(M)}h=g^Th=\mathfrak P_P(h).
\]

The constructor must derive the Riesz vector and the representation theorem
from the matrix inverse. It must not accept \`rieszCoefficients\` or
\`gramRepresentation\` as arbitrary independent fields.

## 4. Safe staged implementation

Do not replace the current public structure in the same patch as the first
C4 build. First compile the existing witness-carrying module after C0/C1/C3
succeed. Then add a separate constructor module in this order:

1. \`GPGramMatrix.lean\`: finite subtype and matrix entries.
2. \`GPGramMatrixExpansion.lean\`: matrix quadratic equals feature quadratic.
3. \`GPGramMatrixInvertible.lean\`: consume an explicit strict-cutoff proof.
4. \`PFunctionalRiesz.lean\`: define inverse-gradient vector and prove the
   pairing identity.
5. \`PAdmissionConstructor.lean\`: construct the node from relation,
   support, cutoff and strict-positivity evidence.

This separation isolates matrix API errors from the already-tested
first-wave modules and from the admission structure.

## 5. CI admission gate

C4 is not admitted now. It is dependency-gated:
- C0 \`SecondgenPreLean\` must finish with exit code zero;
- C1 \`GPFiniteGram\` and C3 \`PFunctional\` must finish with exit code zero;
- the source commit used by C4 must contain the exact source revision whose
  dependencies passed;
- C4 gets a fresh immutable request ID bound to that source commit and
  \`leaner-e-01\`.

A SUBMITTED request is not a successful build. A successful Lake build is
not by itself a kernel-audit or final-certification claim.

## 6. Evidence boundary

This document is a source-level preflight and mathematical implementation
plan. No native worker execution, Lake resolution, Lean elaboration, or
kernel verification is claimed here.
