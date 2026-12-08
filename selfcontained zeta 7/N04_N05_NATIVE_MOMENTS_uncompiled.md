# N04/N05 native Bernoulli and affine determinant layer

Classification: PREPARED_UNCOMPILED. No Lean execution or evidence promotion.

The N01 remote requests retain their original immutable source binding.
This independent next core root is Zeta7Native.N04N05_uncompiled.
The selected remote N01 recipe and original strong conditional closure
are not changed by this batch.

## Exact arithmetic construction

The core finite-rational layer defines list addition, scaling, multiplication
by an affine polynomial and finite sums. The prepared proofs target evaluation
and length preservation without Mathlib.

The Bernoulli layer matches the pinned Mathlib positive recurrence

    Bplus(n) = 1 - sum(k<n) binom(n,k) Bplus(k)/(n-k+1)
    B(n) = (-1)^n Bplus(n)

so B(1)=-1/2. It preserves the exact weight-seven formula

    mu(n) = (-1)^n binom(2*n+7,5) B(2*n+2)/6.

It also defines finite seventh harmonic sums and coefficient-list moments.

The affine determinant layer expands the first row recursively, removing
the selected column and using the alternating cofactor sign. Its intended
identities are length(det(A+X B)) <= n+1 and exact Horner evaluation at a
rational argument. Empty matrices have determinant one. The reference
algorithms are not performance-optimized: Pascal/Bernoulli recursion and
Laplace expansion require efficient refinements for large instances.

## Compatibility gate

Zeta7Spine.NativeMomentCompatibility_uncompiled supplies candidates for
equality of the native binomial, Bernoulli, harmonic and monomial values
with the existing Mathlib-based interfaces, and equality of the native
affine determinant with the original polynomial determinant for the SAME
intercept and slope matrices. This is a separate, not-yet-wired build root.

The original quotient, residue, intercept and slope producers remain
Mathlib-dependent. Polynomial division and the full coefficient-list moment
transfer remain open. No RE-01/02/03/04 is proved, no existing definition
is changed and no new axiom is introduced.

## Exact Python model regression (assistant workspace, not Lean)

1176 binomial entries through row 47;
41 Bernoulli values through index 40, using an independent standard recurrence;
20 weight-seven monomial values;
120 rational affine pencils in dimensions 0 through 5, checked for degree
bound, constant coefficient and top coefficient by independent Leibniz sums;
600 rational determinant evaluations.

All passed in the finite Python Fraction model. The Bernoulli Python model
uses tabulation of the recurrence rather than Lean's recursive reference.
The Lean modules and compatibility proofs have not been elaborated.
No new compiler request is submitted by this source publication.
