# AttackOnPrimes low-rank finite-model wrapper

Branch: `main`  
Target: A-Tier candidate extension  
Status: `PREPARED_UNCOMPILED`

This wrapper registers exact finite models for every multiplicity sector through
arithmetic rank three.  It requires the rank-three orbit wrapper and reads the
new source modules from `../attack-on-primes`.

## Prepared theorem delta

The path spaces are modelled by:

```text
Ω = 1:                         Fin 1
Ω = 2, prime-power sector:     Fin 1
Ω = 2, squarefree sector:      Bool
Ω = 3, prime-power sector:     Fin 1
Ω = 3, mixed 2+1 sector:       Fin 3
Ω = 3, squarefree sector:      Fin 6
```

Each model is provided for both `PeelPath n` and
`WellFoundedPeelPath n`.  The squarefree rank-two Boolean model retains the
canonical endpoint labels `false = least-first` and `true = greatest-first`.

## Native target

```text
+FactorExtremaMonsterLowRankFiniteModelsWorkCheck_uncompiled:leanArts
```

No worker has been assigned and no request has been submitted.  No Lean or Lake
command was run in the assistant workspace.  Prepared source and Lake
registration do not constitute a native work pass, final certification,
database admission, binary publication, or A-Tier promotion.
