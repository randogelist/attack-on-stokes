# Collatz finite prime-support counts

## Exact source endpoint

```text
module:  AttackOnCollatz.PrimeSupportCounts
root:    AttackOnCollatz.COLLATZ_A_TIER_TWO_FINITE_PRIME_COUNT_CLOSURE
package: attack-on-collatz
target:  +AttackOnCollatz.PrimeSupportCounts:leanArts
```

This source isolates two concrete finite arithmetic counts whose pointwise
positivity implies positive shortcut Collatz.

## Basin-prime count

For a target `a`, cutoff `X`, and orbit horizon `T`, define

```text
B(a; X,T)
  = #{p <= X : p is prime and exists s <= T with iterate s p = a}.
```

The Lean definition is

```text
Certificate.basinPrimeCount a X T
```

and the global positivity statement is

```text
Certificate.BasinPrimeCountPositivity
```

meaning that every positive `a` outside `0 mod 3` admits some finite `X,T`
with `B(a;X,T) > 0`.

The module proves

```text
BasinPrimeCountPositivity <-> BasinPrimeSupport.
```

Thus any analytic lower bound proving positivity of this natural-number count
produces the exact prime-in-backward-basin witness required by the certificate
spine. Conversely, one witness gives a positive singleton count.

## Strict smaller-prime coalescence count

For a prime source `p`, cutoff `X`, and common horizon `T`, define

```text
D(p; X,T)
  = #{q <= X : q is prime, q < p, and
                 exists r,s <= T with iterate r p = iterate s q}.
```

The Lean definition is

```text
Certificate.primeDescentCount p X T
```

and the global positivity statement is

```text
Certificate.PrimeDescentCountPositivity.
```

The module proves

```text
PrimeDescentCountPositivity <-> Nonempty PrimeDescentGenerator.
```

The forward direction extracts a finite strict smaller-prime coalescence
certificate for every prime `p > 2`; the reverse direction places any existing
certificate inside finite cutoffs.

## Closure theorem

```text
BasinPrimeCountPositivity
+ PrimeDescentCountPositivity
-> PositiveCollatz.
```

The proof uses the previously isolated two-prime-support closure and the
checked certificate kernel. The finite counts are not probabilistic surrogates:
positivity means that an actual finite prime witness exists and its primality
and orbit equation can be checked.

## Relation to historical AHVRPNT

The historical theorem

```text
AHVR.zeroCountingMeasure_from_primePowers
```

is a sharp-cutoff convergence statement for a corrected prime-power statistic
against compactly supported test functions. It does not, by itself, state
positivity of either `B(a;X,T)` or `D(p;X,T)`.

Consequently the remaining analytic work is not merely to import the existing
AHVRPNT theorem. One needs an adapter that constructs test functions or
arithmetic selectors whose reconstructed prime statistic gives a strictly
positive lower bound for each required finite Collatz support count.

The two missing adapters are now explicit:

```text
AHVRPNT -> BasinPrimeCountPositivity
AHVRPNT -> PrimeDescentCountPositivity
```

No such adapter is claimed in this module.

## Evidence boundary

```text
source commit: fccf5fe57128541a0fcb4fc30842f868af13d519
worker:        leaner-e-08
request:       collatz-prime-support-counts-fccf5fe-e08-r1-20261207
submission:    acknowledged
scheduler:     no run record at the single request-bound observation
native result: unknown
```

The corrected closure-junction dependency is separately submitted at source
commit `4825db9017faf0165ddcd4d6590ac7e8eac7fe58` under request
`collatz-closure-junction-4825db9-e08-r3-20261207`.

Prepared source is not a native work pass. A native work pass would remain
separate from final certification, database admission, and binary publication.
No assistant-local Lean or Lake execution was used.
