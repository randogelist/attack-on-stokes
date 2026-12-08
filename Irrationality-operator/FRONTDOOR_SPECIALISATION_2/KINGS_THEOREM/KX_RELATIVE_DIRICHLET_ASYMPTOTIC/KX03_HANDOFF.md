# KX02 → KX03: relative linear-dominance handoff

Scope: mathematical derivation for the existing KX03 `RelativeLinearSeparation`
contract. No KX03 files are changed by this handoff. No new mathematical
hypothesis is proposed.

## Donors and evidence

- `NumberTheory.FrontdoorSpecialisation2.Kings.kx02_native : KX02`:
  [request-bound native work pass](NATIVE_WORK_PASS.json), source
  5a93aed2188f09ab3ad920eba5b0f9580787b2ce.
- [RelativeTailControl.lean](main-endpoints/RelativeTailControl.lean):
  `kx02_tail_control_of_band : KX02 → RelativeShiftTailControl`.
- [NativeRelativeTailControl.lean](main-endpoints/NativeRelativeTailControl.lean):
  `kx02_native_tail_control : RelativeShiftTailControl`.
  Separate native verification is pending: request
  kings-kx02-tail-5a320f09-e02-r1, source
  5a320f09ca6f034acf47448b8badd1309f4c74ab.
- KX01: `FullDigitBounds.tail` and `FullDigitBounds.cutoff`.
- AX04: `ax04_worker03_outer_norm_summable` for the finite-support
  linear-relation/outer-series interchange.

The verified KX02 band is sufficient even before the optional tail adapter
passes. The adapter does not introduce new mathematics.

## Exact indices and constants

Write q_n = denom b n, M_n = alphabet b 1 n, w_n = weight b 1 n,
and A(r) = relationShift g r. For a fixed nonzero g the KX02 band gives
N >= 1, a0 > 0 and J with

    a0 <= N^(2r) |A(r)| <= 3 a0       (r >= J).

Consequently for r >= J and h >= 0,

    |A(r)| >= a0/N^(2r),
    |A(r+h)| <= 3 |A(r)|/N^(2h) <= 3 |A(r)|.

For full codes c,d whose first differing index is j >= J, set
delta_n = d(n)-c(n) in the signed scalar field, not truncated Nat
subtraction. Then |delta_j| >= 1 and |delta_n| <= M_n.
The actual dirichletLTerm uses q_(n+1) and L-shift n+1.

The constant L-value at shift zero cancels in linearDelta. Absolute
summability and finite support justify

    linearDelta g c d
      = delta_j A(j+1)/q_(j+1) + R_j,
    R_j = sum_{n>j} delta_n A(n+1)/q_(n+1).

Here the first-difference prefix has zero contributions. For all n>j,
apply KX02 at r=j+1 and h=n-j. The same cutoff controls every such n.
The maximal-code tail estimate gives

    |R_j| <= 3 |A(j+1)| sum_{n>j} M_n/q_(n+1)
           <= 6 |A(j+1)|/(w_(j+1) q_(j+1)).

KX01 cutoff gives w_(j+1) >= (j+4)^2 >= 16, so in particular w_(j+1) >= 12.
It follows that

    |R_j| <= |A(j+1)|/(2 q_(j+1))
           <= |delta_j A(j+1)/q_(j+1)|/2.

By reverse triangle and KX02's lower bound,

    |linearDelta g c d|
      >= |delta_j| |A(j+1)|/(2 q_(j+1))
      >= (a0/2) digitScale j c d / N^(2*(j+1))
       = dominanceScale (a0/2) N j c d.

Thus the witness for RelativeLinearSeparation uses the same N and J
as KX02 and the positive constant a=a0/2. No additional asymptotic
growth assumption is needed for this linear-dominance step.
MaximalDigitGrowth is instead used in the polynomial Taylor error step.

## Remaining Lean obligations in KX03

1. Justify finite-support/absolutely summable series interchange and split
   at the first differing index using the actual definitions.
2. Bound the signed digit difference using the full alphabet and apply the
   KX01 maximal-code tail majorant.
3. Apply the KX02 bound, the elementary cutoff w_(j+1)>=12,
   and reverse triangle with the constant a0/2.

This is an on-paper handoff, not a native work pass for KX03 or for
the optional KX02 adapter. No evidence is promoted across source revisions.
