# AHVRPNT–Collatz executable first-return batches

Status: B-Tier conditional Lean assembly. The finite checkers are executable, but no global batch family is asserted. Native compilation remains request-bound.

## Finite section input

For a cutoff `X`, the finite input set is

```text
sectionInputs27 X = {n : Nat | 1 <= n, n <= X, n % 27 = 20}.
```

A raw outcome for one section input is either

```text
reachesOne steps
```

or

```text
firstReturn steps edgeIndex.
```

The first form checks an exact finite path to `1`. The second checks:

```text
0 < steps
source and target are 20 mod 27
no earlier positive return occurs
edgeIndex lies in the finite defect-certificate edge table
that edge is dynamically compatible with source and target.
```

`edgeIndex` has type `Fin C.edges.length`, so it is intrinsically bounded.

## One executable batch

```text
RawSectionOutcomeBatch27 C X
```

stores one raw outcome for every input in `sectionInputs27 X`. Its Boolean checker is

```text
RawSectionOutcomeBatch27.check.
```

Checker soundness returns either a real `ReachesOne` proof or a real `FirstReturn27` witness carried by a checked decreasing edge.

## Cofinal front door

```text
CofinalCheckedSectionOutcomeBatches27 C
```

means that for every threshold `X0`, an accepted batch exists at some cutoff `X >= X0`.

A batch above `n` contains an accepted outcome for the section input `n`. Checked first-return edges strictly decrease

```text
(C.phaseRank (C.stateOf n), C.depth n)
```

in lexicographic natural order. Well-founded induction therefore proves convergence of every section point. The already formalized modulo-9/27 theorem supplies unconditional capture of every hypothetical bad orbit by the section.

The resulting endpoint is

```text
COFINAL_CHECKED_DEFECT_LEX_SECTION_BATCHES_27_IMPLIES_COLLATZ.
```

It also yields published ordinary Collatz, strict prime coalescence descent, and a restriction-compatible tower of finite prime-coalescence certificates.

## Exact equivalence

Under Collatz, every finite section input has a finite path to `1`, so every cutoff has an accepted batch using only `reachesOne` outcomes. Hence, for any fixed certificate `C` with

```text
C.check = true,
```

the branch proves

```text
CollatzConjecture
  <-> CofinalCheckedSectionOutcomeBatches27 C
```

and

```text
PublishedOrdinaryCollatz
  <-> CofinalCheckedSectionOutcomeBatches27 C.
```

The AHVR-facing endpoint is

```text
AHVRPNT_COLLATZ_IFF_COFINAL_CHECKED_FIRST_RETURN_BATCHES_27.
```

## Improvement over `CoversFirstReturns`

The earlier provider

```text
C.CoversFirstReturns
```

requires one global proposition covering every actual first return. The new front door needs only an unbounded sequence of finite accepted batches. A batch may close an input directly by reaching `1`; it need not classify a first return that is irrelevant for that input's convergence proof.

## Evidence boundary

A native work pass would verify the conditional composition and checker soundness at one exact source revision. It would not generate the cofinal batch family, prove the existence of a useful finite defect certificate, or establish unconditional Collatz.
