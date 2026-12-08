# FACTOR-EXTREMA MONSTER — DIRECT ELABORATION-RISK AUDIT

Branch: `main`  
Target: `A-Tier`  
Exact native candidate: `eef10a424e2656d351f9c9b9c12aa38f58808783`  
Preferred request: `monster-direct-propdata-eef10a42-e01-r1`  
Preferred target: `+FactorExtremaMonsterDirectRootWorkCheck:leanArts`  
Assigned worker: `leaner-e-01`  
Classification: `STATIC_ELABORATION_AUDIT_NOT_NATIVE_VERIFICATION`

## 1. Scope

This audit is restricted to the receiver-free project chain required by the
public declaration:

```text
FactorExtremaMonsterDirectRootWorkCheck
  -> FactorExtremaMonsterConcrete
      -> FactorExtremaMonsterWellFounded
          -> FactorExtremaMonsterSemantics
              -> FactorExtremaStructural
```

It deliberately excludes the generic gate receiver and the later canonical,
exact-canonical and terminal wrappers.

The theorem under review is:

```lean
FactorExtrema.Monster.MONSTER_THEOREM
    {n : Nat} (hn : 1 < n) :
    FactorExtrema.Monster.ConcreteMonsterPackage n
```

## 2. Sort boundary

The direct chain uses data-bearing structures in `Type`:

```lean
MultiplicativePeelStep
PeelPath n
MultiplicativeBVDescentWitness n
WellFoundedPeelPath n
WellFoundedMultiplicativeBVDescentWitness n
CollapseCoordinates
```

The theorem package stores such data only through proposition-valued wrappers:

```lean
Nonempty (WellFoundedMultiplicativeBVDescentWitness n)
```

The remaining structures declared in `Prop` contain only proposition-valued
fields:

```lean
ArithmeticGeometrySpectralBridge n
ConcreteMonsterCertificate n
```

Therefore the direct chain contains no projection of `Type`-valued data from a
`Prop` structure. The canonical Prop/data repair is not in this import chain.

## 3. Suffix-product and transition definitions

The recursive definitions are shape-compatible:

```lean
suffixProducts [] = [1]
suffixProducts (p :: ps) = p * ps.prod :: suffixProducts ps

peelSteps [] = []
peelSteps (p :: ps) =
  { factor := p, current := p * ps.prod, next := ps.prod, ... }
    :: peelSteps ps
```

Consequently:

```lean
(peelSteps factors).map (fun step => step.current) ++ [1]
  = suffixProducts factors
```

is definitionally aligned after one induction step. The final transition for a
singleton prime list is `p -> 1`, as required.

The recursive certificate `IsMultiplicativePeel` consumes exactly the same
head current and suffix-product tail. No list-length or head/tail convention is
reversed.

## 4. Path constructors

For `leastPeelPath hn` and `greatestPeelPath hn`, the assigned fields reduce to:

```text
factors       = ascendingFactors n / descendingFactors n
residuals     = suffixProducts factors
factors.prod  = n
factors.length = Omega n
residuals.length = Omega n + 1
residuals.head? = some n
residuals.getLast? = some 1
```

The divisor proof transports

```lean
r ∣ factors.prod
```

through the already proved product identity `factors.prod = n`. The exact
transition equation is stored in each `MultiplicativePeelStep` as:

```lean
factor * next = current
```

The two-direction bounded-variation witness uses the same canonical lists as
the stripping package. Its `rfl` fields reduce to identical constructors on
both sides.

## 5. Strict descent

The positivity induction uses only:

```text
prime.pos
Nat.mul_pos
```

The strict-decrease step applies the pinned order theorem in its actual argument
order:

```lean
lt_mul_of_one_lt_left
    (hb : 0 < b)
    (h : 1 < a) :
    b < a * b
```

with:

```text
b = step.next = ps.prod
a = step.factor = p
```

Thus the source application

```lean
lt_mul_of_one_lt_left hnext hp.one_lt
```

has the correct orientation and conclusion.

## 6. Exact Omega decrease

The pinned arithmetic-function interface used by the source has the required
shape:

```lean
ArithmeticFunction.cardFactors_mul
    (m0 : m != 0) (n0 : n != 0) :
    Omega (m * n) = Omega m + Omega n

ArithmeticFunction.cardFactors_apply_prime
    (hp : p.Prime) :
    Omega p = 1
```

For one transition, the proof obtains:

```text
Omega (factor * next) = Omega factor + Omega next
factor * next = current
Omega factor = 1
```

and reduces the goal to the natural-number arithmetic identity:

```text
Omega next = Omega current - 1
```

The nonzero inputs are supplied by `hp.ne_zero` and `hnext.ne'`. The final
arithmetic step is within the supported Presburger fragment of `omega`.

## 7. Well-founded witness assembly

`wellFoundedPeelPath path` transports membership in `path.steps` by unfolding:

```lean
PeelPath.steps path = peelSteps path.factors
```

The residual-alignment field uses the symmetric form of the proved currents
identity. The least/greatest strict paths are direct applications to the
already constructed least/greatest `PeelPath` objects.

In `wellFoundedMultiplicativeBVDescentWitness hn`, both path-equality fields are
definitional:

```text
least.path = leastPeelPath hn = base.leastPath
greatest.path = greatestPeelPath hn = base.greatestPath
```

No proof irrelevance or quotient transport is needed in this direct layer.

## 8. Five concrete gates

The gate proofs consume exact existing declarations:

```text
least-prime gate:
  Nat.minFac_prime
  minFac_mul_maxProperFactor
  maxProperFactor_lt
  Stripping.leastPrime_strip_factorization
  Rank.omega_maxProperFactor
  leastPeelPath

greatest-prime gate:
  maxPrimeFactor_prime
  maxPrimeFactor_mul_leastPrimeCoatom
  leastPrimeCoatom_lt
  Stripping.greatestPrime_strip_factorization
  Rank.omega_leastPrimeCoatom
  greatestPeelPath

bounded-descent gate:
  PrimeSupport.TROPICAL_PRIME_SUPPORT_LAWS
  CoatomLaws.TROPICAL_COATOM_LAWS
  wellFoundedMultiplicativeBVDescentWitness

spectral gate:
  Mellin.MELLIN_EXTREMA_DUALITY
  Mellin.GIBBS_COMPLEMENT_DUALITY
  Mellin.MOMENT_ENTROPY_DUALITY

collapse gate:
  PrimeSupport.MINFAC_EQ_MAX_PRIME_FACTOR_IFF_PRIME_POWER
  PrimeSupport.primeSupportWidth_eq_zero_iff_primePower
  RankTwo.MIN_MAX_PRIME_PRODUCT_EQ_IFF_OMEGA_EQ_TWO
```

The inspected signatures agree with the arguments supplied in
`FactorExtremaMonsterConcrete.lean`.

The collapse proof's `change` step unfolds only the local `let`, the three
projections of `collapseCoordinates n`, and their reducible definitions. The
resulting proposition is exactly the conjunction returned by the three cited
theorems.

## 9. Package assembly

`ConcreteMonsterPackage n` is a right-associated conjunction of six
propositions. `MONSTER_THEOREM_DIRECT` supplies the six fields in the same
order:

```text
1. StructuralFactorPackage n
2. LeastPrimePeelStatement n
3. GreatestPrimePeelStatement n
4. MultiplicativeBVDescentStatement n
5. ArithmeticGeometrySpectralStatement n
6. ExplicitCollapseStatement n
```

`ConcreteMonsterCertificate n : Prop` repeats those propositions as named
fields. `MONSTER_THEOREM_CERTIFICATE` supplies the same six direct proofs.
The public `MONSTER_THEOREM` is an alias of `MONSTER_THEOREM_DIRECT`, not an
application of the generic gate receiver.

## 10. Work-check surface

`FactorExtremaMonsterDirectRootWorkCheck.lean` imports only the direct concrete
module. Its examples are proposition-level projections from the named
certificate. It requests declaration output for the public package and axiom
output for all five direct gates plus the direct, certificate and public roots.

The expected output volume is below the local diagnostics tail bound under the
normal work-check route. A cache-hit build that omits declaration output must
remain review-required rather than being promoted.

## 11. Static conclusion

No static mismatch was found in:

```text
sort placement
definitional reductions
list recursion orientation
strict-order theorem argument order
Omega additivity theorem arguments
prime-rank simplification
collapse theorem signatures
conjunction field order
receiver-free imports
```

This reduces the remaining uncertainty to native elaboration, target execution,
and the transitive axiom readout.

```text
source prepared:                 true
static elaboration audit:        complete
native FINISHED:                 UNKNOWN
exit code:                       unobserved
declaration readout:             unobserved
axiom readout:                   unobserved
native work pass:                false
final certification:             false
database admission:              false
binary publication:              false
A-Tier promotion:                false
```

This document is not a Lean, Lake, kernel, native-worker, or final-certification
receipt.
