# AttackOnPrimes exact rank-two orbit wrapper

Branch: `main`  
Target: A-Tier candidate extension  
Status: `PREPARED_UNCOMPILED`

This wrapper registers the exact two-point model for the squarefree
arithmetic-rank-two path spaces.  It requires the rank-two orbit wrapper and
reads the source modules from `../attack-on-primes`.

## Prepared theorem delta

For `1 < n`, `Ω n = 2`, and `Squarefree n`, every ordinary path is exactly one
of:

```text
leastPeelPath
greatestPeelPath
```

and every strict certificate is exactly one of:

```text
leastWellFoundedPeelPath
greatestWellFoundedPeelPath.
```

The layer constructs explicit equivalences:

```text
PeelPath n ≃ Bool
WellFoundedPeelPath n ≃ Bool
```

with endpoint coordinates:

```text
least-first    ↦ false
greatest-first ↦ true.
```

## Native target

```text
+FactorExtremaMonsterRankTwoExactOrbitWorkCheck_uncompiled:leanArts
```

No worker has been assigned and no request has been submitted.  No Lean or Lake
command was run in the assistant workspace.  Prepared source and Lake
registration do not constitute a native work pass, final certification,
database admission, binary publication, or A-Tier promotion.
