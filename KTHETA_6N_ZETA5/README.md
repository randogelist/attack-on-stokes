# Fixed KΘ determinant for ζ(5)

The target is `Irrational (riemannZeta (5 : ℂ)).re` via the 6n by 6n
pencil with poles n+1 through 8n, numerator D_n^4 after cancellation,
and the signed prime profile of KTheta.Normalization.Profile.L.

## Native entry points

- `+KTheta6N.Spine.Finite:leanArts` checks the determinant and degree,
  the coefficientwise equivalence for the integer lift, exact valuation
  and logarithm of the signed multiplier, the large-prime selection
  identities and the integer-polynomial irrationality criterion.
- The independent build of a lemma does not verify its application to
  the remaining analytic or arithmetic estimates. This package is source
  for native work checks. It has no recorded final certificate.

The foundation is Lean 4.33.0 and the repository-local NativeMathlib433
at the exact source checkout. The default library is KTheta6N.

## Source history

KTFamily, KThetaNormalizerIntegral and KThetaNormalizerProfile retain the
project's earlier KΘ declarations with adjusted import paths and imports.
The first two lemmas on high-prime minima and their factorizations use
the current six-unit zero-class loss. The package uses the original
threshold 466561 for the signed profile. Its early values do not supply
a small-value estimate.

Portions of KThetaNormalizerIntegral adapt the elementary valuation
arguments from [mo271/Zeta5](https://github.com/mo271/Zeta5/tree/7fe736760f4b96bfdb4334b68e3b3124ecbe10b0).
See the attribution in that file and LICENSE-Apache-2.0.txt.
No external irrationality theorem is imported.
