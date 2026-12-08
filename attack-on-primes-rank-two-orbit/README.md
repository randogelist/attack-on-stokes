# AttackOnPrimes rank-two orbit wrapper

Branch: `main`  
Target: A-Tier candidate extension  
Status: `PREPARED_UNCOMPILED`

This wrapper registers the exact arithmetic-rank-two path-orbit layer without
rewriting the active parent Lake package.

It requires the prime-intersection wrapper and reads:

```text
FactorExtremaMonsterRankTwoOrbit_uncompiled.lean
FactorExtremaMonsterRankTwoOrbitWorkCheck_uncompiled.lean
```

from `../attack-on-primes`.

## Prepared theorem delta

For every `n` with `1 < n` and `Ω n = 2`:

```text
primeFactorPermutationCount n = 1 ∨
primeFactorPermutationCount n = 2
```

with exact alternatives:

```text
primeFactorPermutationCount n = 1 ↔ IsPrimePow n
primeFactorPermutationCount n = 2 ↔ Squarefree n
```

The alternatives are exclusive, and `n` is not prime.  In the squarefree
branch, the least-prime-first and greatest-prime-first paths—and their strict
well-founded certificates—are distinct complete objects.  The count dichotomy
is transported to ordered prime factorizations, ordinary peel paths, and
well-founded peel paths.

## Native target

```text
+FactorExtremaMonsterRankTwoOrbitWorkCheck_uncompiled:leanArts
```

No worker has been assigned and no request has been submitted.  No Lean or Lake
command was run in the assistant workspace.  Prepared source and Lake
registration do not constitute a native work pass, final certification,
database admission, binary publication, or A-Tier promotion.
