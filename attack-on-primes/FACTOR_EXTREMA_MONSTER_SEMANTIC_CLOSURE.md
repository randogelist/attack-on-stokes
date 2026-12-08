# FACTOR-EXTREMA MONSTER — STRENGTHENED SEMANTIC CLOSURE

Branch: `main`  
Target: `FactorExtrema.Monster.MONSTER_THEOREM`  
Status: `STRENGTHENED_PUBLIC_ROOT_SUBMITTED_UNVERIFIED`

## Exact source and request

```text
source  = fc795a09c30b05a5c560f8a81a29979d8d9832d7
request = monster-bv-semantics-fc795a09-e01-r1
worker  = leaner-e-01
target  = +FactorExtremaMonsterConcreteWorkCheck:leanArts
```

Scheduler publication:

```text
c4ab103438d0f0cde3f487580f0628bf946d0453
```

## Why this revision supersedes the first concrete candidate

The first concrete candidate supplied theoremic meanings for all five gate
names, but its multiplicative bounded-descent field contained no explicit
residual path or variation object.  This revision closes that semantic gap.

## Explicit descent model

For a factor list

```text
[p1,p2,...,pk]
```

`suffixProducts` constructs

```text
[p1*p2*...*pk, p2*...*pk, ..., pk, 1].
```

`IsMultiplicativePeel` recursively certifies that the factors are removed from
left to right.  `PeelPath n` additionally records:

```text
- every factor is prime;
- factor product = n;
- factor count = Omega(n);
- the path starts at n;
- every residual divides n;
- residual count = Omega(n)+1;
- the recursive peel certificate.
```

The two canonical paths are:

```text
leastPeelPath     -- nondecreasing prime factors
greatestPeelPath  -- nonincreasing prime factors
```

`MultiplicativeBVDescentWitness n` packages both paths, proves that they have
the same prime-factor multiset, and gives the exact discrete variation laws

```text
leastPath.variation = Omega(n)
greatestPath.variation = Omega(n).
```

No continuous analytic bounded-variation claim is inferred.

## Spectral bridge

`ArithmeticGeometrySpectralBridge n` is an explicit proposition-valued
structure containing:

```text
MellinExtremaDuality n
GibbsComplementDuality n
MomentEntropyDuality n.
```

It therefore records the exact divisor Mellin reflection, kernel gauge, Gibbs
transport, reflected expectation, centered-moment parity, variance symmetry,
and entropy symmetry used by the public theorem.

## Explicit collapse map

The terminal map is:

```lean
collapseCoordinates n =
  { leastPrime := n.minFac
    greatestPrime := maxPrimeFactor n
    rank := Omega n }
```

The collapse gate proves:

```text
leastPrime = greatestPrime iff n is a prime power;
primeSupportWidth(n) = 0 iff n is a prime power;
for composite n,
  leastPrime * greatestPrime = n iff rank = 2.
```

## Public root

```lean
FactorExtrema.Monster.MONSTER_THEOREM
```

has only:

```text
n : Nat
hn : 1 < n
```

as explicit inputs.  It consumes no gate-class premise, free assembly map,
dummy instance, selected integer, theorem-equivalent assumption, or
computational-compression premise.

## Evidence boundary

The source, work-check, and Lake registration have been read back.  Static
inspection found no `sorry`, `admit`, `unsafe`, or explicit `axiom`
declaration.  This is not native elaboration evidence.

The required next evidence is one exact Worker-1 terminal receipt with:

```text
state = FINISHED
exit_code = 0
source/package/target/worker binding matched
all requested declarations present
all requested #print axioms lines present
no sorryAx or project research axiom
```

A native work pass remains distinct from final certification, database
admission, and binary publication.
