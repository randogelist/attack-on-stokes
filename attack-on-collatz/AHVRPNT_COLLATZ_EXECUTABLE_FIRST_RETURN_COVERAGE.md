# AHVRPNT–Collatz executable first-return coverage

Status: B-Tier conditional Lean assembly. The source introduces no axiom,
`sorry`, or `admit`. Native compilation is request-bound and remains separate
from final certification.

## Purpose

The modulo-27 defect route previously retained the global proposition

```text
DefectLexReturnCertificate27.CoversFirstReturns C
```

as the substantive open input. That proposition quantifies over all actual
first returns and is not itself an executable finite check.

`AHVRSupportExecutableFirstReturnCoverage27.lean` replaces it by finite Boolean
coverage checks over bounded source/time rectangles.

## Finite checker

For cutoffs `X` and `H`, the checker

```text
boundedFirstReturnCoverageCheck27 C X H
```

enumerates:

```text
n in {1 <= n <= X : n = 20 mod 27}
t in {1, ..., H}.
```

For each cell `(t,n)`, it first checks whether `t` is the first positive return
time of `n` to `20 mod 27`. If not, the cell is accepted. If so, it scans the
finite edge list `C.edges` and requires at least one dynamically compatible
edge.

The first-return recognition checks:

```text
0 < t
n = 20 mod 27
T^t(n) = 20 mod 27
T^j(n) != 20 mod 27 for every 0 < j < t.
```

The compatible-edge scan checks the existing
`DefectLexReturnCertificate27.EdgeCompatible` predicate. Direct paths to `1`
are deliberately absent. Thus this checker verifies the open return-coverage
obligation rather than re-encoding Collatz through a direct-hit search.

## Exact finite specification

The source proves

```text
boundedFirstReturnCoverageCheck27 C X H = true
  <-> BoundedFirstReturnCoverage27 C X H.
```

Both directions are internal:

* Boolean first-return recognition is sound and complete;
* the finite edge-list scan is sound and complete;
* the source and time loops are finite `List.all` checks.

## Global and cofinal equivalences

The original global coverage proposition is identified exactly with all finite
checks:

```text
C.CoversFirstReturns
  <-> forall X H,
       boundedFirstReturnCoverageCheck27 C X H = true.
```

It is also enough for checked rectangles to occur cofinally in both cutoffs:

```text
C.CoversFirstReturns
  <-> CofinalBoundedFirstReturnCoverageChecks27 C.
```

The cofinal condition means:

```text
forall X0 H0,
  exists X >= X0, exists H >= H0,
    boundedFirstReturnCoverageCheck27 C X H = true.
```

Any fixed first return has finite source and time coordinates, so one larger
checked rectangle certifies it.

## Closure chain

For a finite defect certificate `C`, the new front door is

```text
C.check = true
+ CofinalBoundedFirstReturnCoverageChecks27 C
-> CollatzConjecture
-> PublishedOrdinaryCollatz
-> PrimeCoalescenceDescent
-> Nonempty NestedCheckedRawPrimeCoalescenceBatches.
```

Public endpoints:

```text
COFINAL_EXECUTABLE_FIRST_RETURN_COVERAGE_27_IMPLIES_COLLATZ

COFINAL_EXECUTABLE_FIRST_RETURN_COVERAGE_27_IMPLIES_PUBLISHED_COLLATZ

AHVRPNT_PRIME_SUPPORT_OF_COFINAL_EXECUTABLE_COVERAGE_27

nonempty_nestedPrimeBatches_of_cofinalExecutableCoverage27
```

## Mathematical frontier

The remaining non-tautological obligation is now a concrete finite-verification
program:

1. construct one finite `DefectLexReturnCertificate27` whose edge checker
   returns `true`;
2. establish successful bounded first-return coverage checks on a cofinal
   family of source/time rectangles.

Unlike the earlier deterministic search that also allowed direct paths to `1`,
cofinal success of these coverage checks is not definitionally or immediately
Collatz-equivalent. It is exactly the missing arithmetic completeness theorem
for the finite return-edge system.

A native work pass would verify only this conditional Lean reduction at its
exact source revision. It would not manufacture the finite certificate, prove
cofinal coverage, establish unconditional Collatz, or constitute final
certification/database admission.
