# AttackOnPrimes rank-three orbit wrapper

Branch: `main`  
Target: A-Tier candidate extension  
Status: `PREPARED_UNCOMPILED`

This wrapper registers the arithmetic-rank-three path-count classification.  It
requires the exact rank-two orbit wrapper and reads the new source modules from
`../attack-on-primes`.

## Prepared theorem delta

For `1 < n` and `Ω n = 3`, the distinct path-order count is exactly one of:

```text
1, 3, 6.
```

The alternatives are characterized by:

```text
count = 1 ↔ IsPrimePow n
count = 3 ↔ ¬IsPrimePow n ∧ ¬Squarefree n
count = 6 ↔ Squarefree n.
```

The resulting structural trichotomy is exclusive.  The same count trichotomy
is transported to ordered prime factorizations, ordinary peel paths, and strict
well-founded peel paths.

## Native target

```text
+FactorExtremaMonsterRankThreeOrbitWorkCheck_uncompiled:leanArts
```

No worker has been assigned and no request has been submitted.  No Lean or Lake
command was run in the assistant workspace.  Prepared source and Lake
registration do not constitute a native work pass, final certification,
database admission, binary publication, or A-Tier promotion.
