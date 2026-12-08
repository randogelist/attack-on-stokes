# AttackOnPrimes sharp-extrema wrapper

Branch: `main`  
Target: A-Tier candidate extension  
Status: `PREPARED_UNCOMPILED`

This wrapper package registers the sharp path-count modules without rewriting
the concurrently edited `attack-on-primes/lakefile.toml`.

It requires the existing `AttackOnPrimes` package and reads the new source files
from `../attack-on-primes`:

```text
FactorExtremaMonsterSharpBounds_uncompiled.lean
FactorExtremaMonsterSharpBoundsWorkCheck_uncompiled.lean
FactorExtremaMonsterSharpExtremaV2_uncompiled.lean
FactorExtremaMonsterSharpExtremaV2WorkCheck_uncompiled.lean
```

The earlier file

```text
FactorExtremaMonsterSharpExtrema_uncompiled.lean
```

is a superseded, unregistered draft.  Only the V2 source and V2 work-check are
registered here.

## Prepared theorem delta

The sharp-bounds layer states:

```text
1 <= primeFactorPermutationCount n <= (Omega n)!
```

and, for nonzero `n`, identifies equality at the upper bound with squarefree
structure.

The V2 exact-extrema layer additionally states, for `1 < n`:

```text
primeFactorPermutationCount n = 1 <-> IsPrimePow n
```

It transports this characterization to the finite cardinalities of ordered
prime factorizations, ordinary peel paths, and strict well-founded peel paths.
It also identifies prime-power structure with uniqueness of the complete path
objects.

## Native targets

Diagnostic order:

```text
+FactorExtremaMonsterSharpBoundsWorkCheck_uncompiled:leanArts
+FactorExtremaMonsterSharpExtremaV2WorkCheck_uncompiled:leanArts
```

No worker has been assigned and no request has been submitted.  No Lean or Lake
command was run in the assistant workspace.  Prepared source and Lake
registration do not constitute a native work pass, final certification,
database admission, binary publication, or A-Tier promotion.
