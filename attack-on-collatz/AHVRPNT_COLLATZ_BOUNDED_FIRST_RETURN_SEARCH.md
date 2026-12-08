# AHVRPNT–Collatz bounded first-return search

Status: B-Tier conditional Lean assembly. No assistant-local Lean or Lake
execution was performed. Native work evidence is request-bound.

## Deterministic search

`AHVRSupportBoundedFirstReturnSearch27.lean` fixes an explicit finite search at
step budget `H`.

For one section input `n`, the candidate list contains, in order:

1. `reachesOne t` for every `1 <= t <= H`;
2. `firstReturn t edgeIndex` for every `1 <= t <= H` and every edge index in
   the finite `DefectLexReturnCertificate27` table.

The function

```text
boundedSectionOutcomeSearch27 C H n
```

returns the first candidate accepted by the existing Boolean outcome checker.
Its soundness theorem is

```text
boundedSectionOutcomeSearch27_sound
```

so every returned result is already a checked direct path to one or a checked
first-return edge.

## Finite cutoff search record

```text
SuccessfulBoundedSectionOutcomeSearch27 C X
```

contains:

```text
budget : Nat
batch  : RawSectionOutcomeBatch27 C X
found  : for every section input n <= X,
         boundedSectionOutcomeSearch27 C budget n
           = some (batch.outcome n)
```

The theorem `SuccessfulBoundedSectionOutcomeSearch27.batch_check` converts this
record into one accepted finite raw batch.

## Cofinal search provider

The residual provider is

```text
CofinalSuccessfulBoundedSectionOutcomeSearch27 C
```

meaning that the explicit bounded search succeeds, with a cutoff-dependent
uniform time budget, at arbitrarily large source cutoffs.

It implies the previous cofinal accepted-batch interface and therefore yields:

```text
CollatzConjecture
PublishedOrdinaryCollatz
PrimeCoalescenceDescent
Nonempty NestedCheckedRawPrimeCoalescenceBatches
```

through the endpoints

```text
COFINAL_BOUNDED_FIRST_RETURN_SEARCH_27_IMPLIES_COLLATZ
COFINAL_BOUNDED_FIRST_RETURN_SEARCH_27_IMPLIES_PUBLISHED_COLLATZ
AHVRPNT_PRIME_SUPPORT_OF_COFINAL_BOUNDED_FIRST_RETURN_SEARCH_27
nonempty_nestedPrimeBatches_of_cofinal_boundedFirstReturnSearch27
```

## Exact converse

`AHVRSupportBoundedFirstReturnSearchEquivalence27.lean` proves the converse.
Assume `CollatzConjecture`. For a finite cutoff `X`, choose one finite
reach-to-one time for every section input below `X` and define

```text
collatzSectionSearchBudget27 hCollatz X
```

as the sum of those finitely many times. Every individual time is bounded by
that sum. The corresponding direct `reachesOne` candidate therefore occurs in
the fixed deterministic candidate list. Since it passes the Boolean checker,
the first-success search returns an accepted result.

Thus Collatz produces a successful deterministic search at every cutoff, and
hence cofinally.

For any fixed finite defect certificate `C` satisfying

```text
C.check = true
```

the branch proves the exact equivalences

```text
CollatzConjecture
  <-> CofinalSuccessfulBoundedSectionOutcomeSearch27 C

PublishedOrdinaryCollatz
  <-> CofinalSuccessfulBoundedSectionOutcomeSearch27 C

CofinalSuccessfulBoundedSectionOutcomeSearch27 C
  <-> CofinalCheckedSectionOutcomeBatches27 C.
```

The AHVR-facing endpoint is

```text
AHVRPNT_COLLATZ_IFF_COFINAL_BOUNDED_FIRST_RETURN_SEARCH_27
```

## Interpretation

The fixed deterministic search is not merely a sufficient certification
procedure. Relative to one checked finite edge table, its cofinal success is an
exact reformulation of Collatz.

The finite edge table does not need to classify every successful input by a
first-return edge: a direct finite path to `1` is accepted first. The search
front door is therefore weaker than a global `CoversFirstReturns` premise while
remaining completely finite at every cutoff.

## Remaining mathematical obligation

The formal reduction does not prove that there exists a useful finite
`DefectLexReturnCertificate27` whose checker succeeds and whose deterministic
search succeeds cofinally. That existence statement is now the isolated
constructive target:

```text
exists C : DefectLexReturnCertificate27,
  C.check = true and
  CofinalSuccessfulBoundedSectionOutcomeSearch27 C.
```

By the exact equivalence, proving this target proves Collatz; conversely,
Collatz supplies cofinal search success for every already checked finite edge
table. No unconditional Collatz claim follows from the interface alone.
