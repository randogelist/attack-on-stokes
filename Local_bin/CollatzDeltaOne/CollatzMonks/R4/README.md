# CollatzMonks R4 — arithmetic reduction

This is a PreLean overlay on randogelist/attack-on-stokes at
635389e5f9585ed901833ee56daea8cda93ba9c3, Local_bin/CollatzDeltaOne.
The existing CollatzMonks.+ glob covers the new files. The entry point
is +CollatzMonks.R4.main:leanArts. No native build is claimed.

A N counts eventual successes in [1,N]. B T N counts unresolved
indices j in [0,N) for the starts P j = 3j+2 at ordinary deadline T.
All exponents in Lean are natural numbers. There are no real-power
rounding conventions in the statements.

## Failure amplification

A failure gives an odd failure 2i+1 coprime to 3 by taking a failed
P j and stripping factors of two. For each such i, choose two children
a,b satisfying P a = q(2i+1), P b = q'(2i+1). The q values are powers
of two. For i mod 9 equal to 0,2,3,5,6,8 the pairs are respectively
(2,8), (4,16), (8,32), (1,4), (2,32), (1,16). Both child labels are
again odd failures coprime to 3, since the odd input 2a+1 reaches P a
in two steps and 1 itself cannot yield a failed P a. Each child has
a unique parent by uniqueness of the odd part. Both indices are below
22(i+1). Across different depths overlaps are allowed.

Let D=i+1. At depth r this gives 2^r distinct unresolved indices below
D times 22^r at every deadline. Bracket N between D times 22^r inclusive
and D times 22^(r+1) exclusive. Since 22^2 < 2^9, failure forces

    N^2 < (22D)^2 B(T,N)^9 for every N ≥ D and every T.

Thus Sparse, the existence for every k,L of N ≥ L and T with
k B(T,N)^9 < N^2, implies full convergence. Conversely full convergence
gives a common finite deadline on any prefix. Sparse is an equivalent
finite-search formulation. No unconditional existence of the cofinal
witnesses is proved. Each witness can be checked without evaluating A.

## Density route

POWER uses (A^2 B)^10 ≤ N^21 cofinally. Relaxed uses (A^2 B)^5 ≤ N^11.
Nonvanishing and the native R3 bridge yield N < d A eventually. Relaxed
then implies B^5 ≤ d^10 N on its cofinal witnesses. The ninth-power
estimate converts this into Sparse. POWER implies Relaxed.

If POWER holds but Collatz fails, the share must tend to zero.
For large N, A < N/8. At least floor(N/2)-A progression entries remain
unresolved by any T, so B ≥ N/4. Substitution into POWER gives
A^20 ≤ 4^10 N^11 cofinally. R4.of_growth therefore needs only the
negation of that small-basin condition alongside POWER. A lower bound
of order N^(3/5)/log N would suffice, with no numerical constant needed.

## Evidence and open work

Check.mjs checks the twelve affine edge formulas in Branch.lean.
It also independently computes the depth-six weighted sum using integer
fifth-power comparisons. The minimum rounded sum is 104325 at residue
2023 modulo 2187, in units of 1/100000. At depth j the dynamic program
uses residues modulo 3^(j+1) and the accumulated sum of inverse exponents.
Each allowed inverse step divides by 3, reducing available precision by
one ternary digit. End weights are zero if 2^s ≤ 729. Otherwise each
weight is rounded down before summation. The six-step check is separate
from the Lean proof. Neither the tree-to-basin growth theorem for those
weights nor a proof of POWER is assumed to have been verified.

The central missing upper bound is Sparse, or Relaxed with nonvanishing.
A different proof of POWER alone would also meet the arithmetic target.
