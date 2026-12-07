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

The new residual provider is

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

## Improvement over arbitrary batches

The earlier interface required existence of some accepted finite batch. The new
interface fixes the candidate enumeration and search order. An external program
no longer chooses an arbitrary proof format; it only evaluates a deterministic
finite search and records its returned outcomes.

## Remaining obligation

The current module proves the forward closure

```text
cofinal deterministic search success -> Collatz.
```

A converse can be added by extracting, from Collatz on each finite cutoff, one
uniform budget dominating all chosen reach-to-one times. That converse is a
finite-max construction and is not required for soundness of the search front
door.

No theorem here proves that the search succeeds cofinally, constructs the
finite defect certificate, or establishes unconditional Collatz.
