# secondgen Lean implementation plan

## Package policy

- Keep the package opt-in; do not change repository default targets.
- Use the repository's pinned Lean 4.33.0 / Mathlib dependency only after
  checking the actual Lake configuration and imported package closure.
- Do not copy the full FDSP2 implementation into secondgen. Prefer a narrow
  adapter to its public declarations and exact source package.
- Keep all conjectural providers explicit in theorem arguments or named
  assumption structures.
- No `sorry`, `admit`, hidden axiom, or theorem-shaped placeholder.

## Candidate public interfaces

The following are design signatures, not yet Lean-checked declarations.

1. `GPMeasure`: the discrete measure on pairs ((n^{-2},\log n)), with
   explicit summability and moment theorems.
2. `gpMoment`: the moment identity
   `integral (t^k * x^m) d(mu_GP) = (-1)^m * zetaDeriv(m, 2*k+3)`.
3. `gpGram`: the finite sesquilinear Gram form and its positive
   semidefiniteness.
4. `FiniteRelationIdeal I`: the kernel of evaluation of multivariate
   rational polynomials at the selected coordinate family.
5. `PFunctional P`: the evaluated differential of a relation on a declared
   tangent vector.
6. `FDSPBoundaryAdapter`: an independently proved extension from the
   positive-parameter jet domain to the boundary value, if available.
7. `AHVRGramAdapter`: a map preserving the GP pairing, with the exact
   AHVRPNT hypotheses explicit.
8. `PAdmissionData`: the arithmetic relation object, functional jets,
   admissible deformations, and spectral representation, without asserting
   their compatibility.
9. `PCoherence`: the theorem proving the required commuting diagrams.
10. `UniversalPRealization`: forward realization and reconstruction maps.
11. `GlobalPClosure`: exact identification of the relation kernel.

## First source batch

Author only after static import inspection:

- `Spine/Foundations/GPMeasure.lean`
- `Spine/Foundations/ApéryAnchor.lean`
- `Spine/FDSP/BoundaryJet.lean`
- `Spine/Admission/RelationIdeal.lean`
- `Spine/Admission/PFunctional.lean`
- `Spine/Admission/Main.lean`

The first batch should establish definitions and elementary GP identities.
Do not include AHVRPNT, QQRH, KING/Royal Court, or global closure in the
initial compile target.
