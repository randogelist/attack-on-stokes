# ZETA7 native kernel — N01

This is the first Mathlib-independent source layer for the ZETA7 receiver.
It depends only on the Lean 4.33.0 core toolchain and has an empty Lake
package lock.

The finite polynomial representation uses lists of Int and Rat coefficients
in ascending degree order. It supplies coefficient lookup, safe degree
upper bounds, Horner evaluation and the integer recurrence for clearing
a rational denominator power.

The exact theorem connecting scaledEval to Rat evaluation is deliberately
not claimed yet. Neither this module nor this package proves the real
completion, Bernoulli construction, standard zeta identification, or the
Strong Conditional Closure.

File FinitePolynomial_uncompiled.lean remains marked until its exact native
worker compilation succeeds. This package is independent of
selfcontained zeta 7/native-foundation and contains no Mathlib dependency.
