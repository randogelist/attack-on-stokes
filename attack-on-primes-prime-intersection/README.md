# AttackOnPrimes prime-intersection wrapper

Branch: `main`  
Target: A-Tier candidate extension  
Status: `PREPARED_UNCOMPILED`

This wrapper registers the prime-intersection layer without rewriting the
concurrently edited parent `attack-on-primes/lakefile.toml`.

It requires the sharp-extrema wrapper and reads the new source files from
`../attack-on-primes`:

```text
FactorExtremaMonsterPrimeIntersection_uncompiled.lean
FactorExtremaMonsterPrimeIntersectionWorkCheck_uncompiled.lean
```

## Prepared theorem delta

For every natural `n` with `1 < n`, the layer states:

```text
(IsPrimePow n ∧ Squarefree n) ↔ n.Prime
```

and the equivalent count-theoretic form:

```text
(primeFactorPermutationCount n = 1 ∧
 primeFactorPermutationCount n = (Ω n)!) ↔ n.Prime.
```

The result is transported to:

```text
OrderedPrimeFactorization n
PeelPath n
WellFoundedPeelPath n
```

through their finite cardinalities.  It also identifies primality with complete
path-object uniqueness together with factorial cardinality.

The proof does not assume a separate prime-power/squarefree intersection
bridge.  It reads rank one from simultaneous count extrema and reconstructs the
unique prime factor from the canonical factor list.

## Native target

```text
+FactorExtremaMonsterPrimeIntersectionWorkCheck_uncompiled:leanArts
```

No worker has been assigned and no request has been submitted.  No Lean or Lake
command was run in the assistant workspace.  Prepared source and Lake
registration do not constitute a native work pass, final certification,
database admission, binary publication, or A-Tier promotion.
