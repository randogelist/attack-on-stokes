# AHVRPNT–Collatz monotone first-return coverage defect

Status: B-Tier conditional Lean assembly. The source introduces no axiom,
`sorry`, or `admit`. Native compilation is request-bound and is not final
certification.

## Purpose

The modulo-27 branch has an executable finite checker

```text
boundedFirstReturnCoverageCheck27 C X H
```

for the substantive arithmetic obligation that every actual first return to
`20 mod 27` is represented by one compatible edge of a finite
`DefectLexReturnCertificate27`.

The new module

```text
AttackOnCollatz/AHVRSupportFirstReturnCoverageDefect27.lean
```

adds monotonicity, explicit failure witnesses and a scalar obstruction.

## Downward closure and persistent failure

If `X <= Y` and `H <= K`, a successful check on `(Y,K)` implies a successful
check on `(X,H)`. In particular, for diagonal squares,

```text
diagonalFirstReturnCoverageCheck27 C N
  := boundedFirstReturnCoverageCheck27 C N N
```

one has

```text
N <= M
+ diagonalFirstReturnCoverageCheck27 C M = true
-> diagonalFirstReturnCoverageCheck27 C N = true.
```

The contrapositive is formalized constructively for the Boolean values:

```text
N <= M
+ diagonalFirstReturnCoverageCheck27 C N = false
-> diagonalFirstReturnCoverageCheck27 C M = false.
```

Thus an uncovered first return, once visible, remains visible at every larger
scale.

## Explicit finite failure witness

```text
FirstReturnCoverageFailureWitness27 C X H
```

contains:

```text
source      : Nat
source_mem  : source in sectionInputs27 X
steps       : Nat
steps_le    : steps <= H
firstReturn : FirstReturnAtTime27 steps source
uncovered   : every edge in C.edges is incompatible with this return.
```

The source proves

```text
not BoundedFirstReturnCoverage27 C X H
  <-> Nonempty (FirstReturnCoverageFailureWitness27 C X H).
```

This converts a failed bounded coverage proposition into concrete finite data.

## Scalar defect

The diagonal scalar defect is

```text
diagonalFirstReturnCoverageDefect27 C N =
  if diagonalFirstReturnCoverageCheck27 C N = true then 0 else 1.
```

The module proves:

```text
defect C N = 0 <-> diagonal checker C N = true

defect C N = 1 <-> diagonal checker C N = false

defect C N = 1
  <-> Nonempty (FirstReturnCoverageFailureWitness27 C N N).
```

The defect is monotone nondecreasing in `N`. Hence

```text
forall N, defect C N = 0
```

is equivalent to

```text
forall N0, exists N >= N0, defect C N = 0.
```

The formal dichotomy is:

```text
AllDiagonalFirstReturnCoverageDefectsZero27 C
or
PersistentDiagonalFirstReturnCoverageDefect27 C.
```

The second alternative means that the defect equals one at every scale above
some finite threshold.

## Closure chain

For one finite edge certificate `C`:

```text
C.check = true
+ CofinalZeroDiagonalFirstReturnCoverageDefects27 C
-> CollatzConjecture
-> PublishedOrdinaryCollatz
-> PrimeCoalescenceDescent.
```

Public endpoints:

```text
COFINAL_ZERO_DIAGONAL_FIRST_RETURN_DEFECT_27_IMPLIES_COLLATZ

COFINAL_ZERO_DIAGONAL_FIRST_RETURN_DEFECT_27_IMPLIES_PUBLISHED_COLLATZ

AHVRPNT_PRIME_SUPPORT_OF_COFINAL_ZERO_DIAGONAL_RETURN_DEFECT_27
```

There is also a one-way gap theorem:

```text
C.check = true
+ not CollatzConjecture
-> PersistentDiagonalFirstReturnCoverageDefect27 C.
```

Thus a hypothetical counterexample forces a finite unsupported-return witness
which remains present in every larger diagonal computation.

## Evidence boundary

The module does not construct the finite edge certificate or prove that its
scalar defect vanishes. It formalizes the exact finite obstruction and the
conditional closure. A native work pass verifies only this source composition
at its exact revision; it does not establish unconditional Collatz, final
certification, database admission or published binary supply.
