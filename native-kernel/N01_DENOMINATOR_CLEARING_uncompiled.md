# N01 denominator clearing — prepared core candidate

Source: Zeta7Native/DenominatorClearing_uncompiled.lean.
Target: +Zeta7Native.DenominatorClearing_uncompiled:leanArts.
Package: native-kernel. Toolchain: leanprover/lean4:v4.33.0.

The source uses the existing finite coefficient lists and native Int/Rat
arithmetic. Core Rat lemmas were inspected at the toolchain tag (not executed).
The intended exact identity for b != 0 and length(p) <= k+1 is

    evalIntegerRat(p, a/b) * b^k = scaledEval(p,a,b,k).

For b > 0 and nonzero evaluation this yields an integer numerator of
absolute value >= 1, the rational lattice spacing inequality, and the
strict-subunit contradiction.

A separate Python Fraction regression of the same mathematical recurrence
checked 168696 identities and 78864 positive-denominator nonzero floors:
lengths 0..4, coefficients -2..2, a=-4..4, b in {-4,..,-1,1,..,4},
and k=max(length-1,0)..max(length-1,0)+2. All passed.

This checks the finite arithmetic model only. The Lean proof has not been
elaborated or checked. No worker was assigned, and no existing source
theorem or RE input has been replaced. The compatibility bridge to actual
real-valued Mathlib polynomial evaluation, including the zero-denominator
case of the original theorem, is separate work. The native real completion
and standard zeta identification are still open.
