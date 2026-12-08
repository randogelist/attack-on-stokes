# Zero-derived diagonal completion

Status: B-Tier prepared source; no native compilation, axiom audit or final certification.

Source: [LanglandsDiagonalOperator_uncompiled.lean](MasterPackage/LanglandsDiagonalOperator_uncompiled.lean).
The unified entrypoint imports this module. The earlier independent four-sector
receiving route is published and indexed by LANGLANDS_INDEPENDENT_CLOSURE.json.

## Actual maximal multiplication graph

For a centered completed function F with supplied exact divisor and
multiplicities, put m(t) = multiplicity(F,it). Use the Hilbert space

    H = l2({(t,j) : t real, j : Fin m(t)}; C).

The operator is the maximal diagonal graph

    D(T) = {x in H : (t*x_(t,j)) in H},
    (Tx)_(t,j) = t*x_(t,j).

Finite sums of coordinate singles lie in the domain and converge to each
Hilbert vector. Thus the domain is dense. The graph is functional and
linear, and closed because every coordinate equation is closed. For an
adjoint pair (u,v), testing against the coordinate vector at (t,j) forces
v_(t,j) = t*u_(t,j). Conversely, these coordinate equations imply the
adjoint pairing by the Hilbert inner-product sum. This proves equality
with the actual adjoint graph, not merely symmetry.

For each real t, the eigenspace is linearly equivalent to C^(m(t)), by
restriction to and extension from its exact multiplicity-copy fiber.
Its dimension is m(t), not a weighted one-dimensional surrogate.
Under PLSI conservation the full divisor ordinate measure agrees with
the critical trace; consequently the eigenspace dimension equals the
mass at {t} of the full ordinate measure.

The exact alignment with the existing AHVRPNT family yields convergence
of its prime statistic to the integral against this full counting
measure. The statement concerns a counting/trace measure; it is not
a claim that an infinite zero count is the finite spectral measure of
one Hilbert vector.

## Scope

This constructs the operator from the supplied zero divisor and its
multiplicities. It is not a prime-only Hilbert–Polya construction and
does not identify the operator with the historical PrincipalAHVR
operator, determinant or resolvent. Full analytic identification of
the original AHVR operator, and the complete spectral-set/resolvent
theorem (as opposed to the exact eigenspaces), remain separate.
The prepared root equivalence retains the independent master
consequence record, so it does not assert any conjecture.

## Main endpoint

    MasterPackage.LanglandsDiagonalOperator.
      ROOT_IFF_CONSEQUENCES_AND_DIAGONAL_CERTIFICATES

Prepared native target:
    +MasterPackage.LanglandsDiagonalOperator_uncompiled:leanArts

No worker assignment was used, no goal or provider pin was changed,
and no existing evidence was promoted. New declarations contain no
explicit axiom or admitted proof on static source inspection only.
