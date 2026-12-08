# Original MONSTER_THEOREM — minimal target and finite-field audit

Branch: `main`  
Target: A-Tier  
Declaration: `MonsterTheorem.MONSTER_THEOREM`  
Source: `6b0a46eca1b6f3baf2270be273f8f852c15ffa80`  
Request: `monster-theorem-public-root-6b0a46ec-e01-r1`  
Worker: `leaner-e-01`  
Classification: `STATIC_AUDIT_NOT_NATIVE_VERIFICATION`

## 1. Exact theorem

```lean
MonsterTheorem.MONSTER_THEOREM
    {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p)
    (F : (ZMod (mersenne p))[X])
    (hF : 0 < F.natDegree)
    (hmap : ∀ x : ZMod (mersenne p),
      traceIter x (p - 2) = 0 →
      traceIter (F.eval x) (r - 2) = 0) :
    2 ^ (p - r) ≤ F.natDegree
```

The theorem assumes primality only for the selected Mersenne modulus. It does
not assert that every Mersenne number is prime.

This declaration is distinct from
`FactorExtrema.Monster.MONSTER_THEOREM`. Evidence for the two declarations is
not interchangeable.

## 2. Minimal work-check

```text
attack-on-primes/MonsterTheorem/PublicRootWorkCheck.lean
module = MonsterTheorem.PublicRootWorkCheck
target = +MonsterTheorem.PublicRootWorkCheck:leanArts
```

The package already registers the root library `MonsterTheorem`. Under the
pinned Lake model, submodules of a registered root are part of that library and
a leading `+` resolves an explicit module. No additional `lean_lib` is needed.

The module forces an arbitrary theorem application and emits only:

```lean
#check @MonsterTheorem.MONSTER_THEOREM
#print axioms MonsterTheorem.MONSTER_THEOREM
```

The root-level axiom readout is transitive over the complete proof term.

## 3. Mathematical spine

The direct proof is:

```text
traceIter / seedSet
  -> seedSet_card_of_torus
  -> mersenne_seedSet_card
  -> degree_lower_of_full_fibre
  -> MONSTER_THEOREM
```

For an odd prime `q` with `2^(k+2) | q+1`, the torus argument constructs
`2^k` distinct traces in `ZMod q` annihilated by the depth-`k` trace iterate.
The polynomial degree gives the matching upper bound, hence exact seed-set
cardinality. Applying the target polynomial and counting roots gives the degree
lower bound.

## 4. Pinned interface checks

The following source interfaces were checked against the pinned
`NativeMathlib433` foundation.

### Polynomial degree

```lean
Polynomial.natDegree_sub_C
Polynomial.natDegree_pow
Polynomial.card_le_degree_of_subset_roots
```

`natDegree_sub_C` is an unconditional equality in the relevant domain context,
so subtracting the constant `2` preserves the degree of the squared iterate.

### Algebraic closure and prime field

```lean
IsAlgClosed.exists_pow_nat_eq
Subfield.mem_bot_iff_pow_eq_self
mem_bot_iff_intCast
```

The first theorem accepts a positive natural exponent. The latter two identify
Frobenius-fixed elements with the prime subfield and then with an integer cast,
which is exactly the descent used to obtain an element of `ZMod q`.

### Characteristic and Frobenius

```lean
CharP.cast_eq_zero_iff
add_pow_expChar
```

The source uses the actual characteristic-`q` interface. The Frobenius identity
has the required form `(x+y)^q = x^q+y^q`.

### Primitive roots

```lean
IsPrimitiveRoot.iff_orderOf
IsPrimitiveRoot.pow_eq_one_iff_dvd
IsPrimitiveRoot.pow_inj
Nat.eq_prime_pow_of_dvd_least_prime_pow
```

The source supplies exponents strictly below the primitive order to `pow_inj`.
The order argument follows the same least-prime-power pattern used in the
pinned Lucas–Lehmer implementation.

## 5. High-risk proof steps

The static audit found the following steps shape-correct:

```text
ζ^H = -1 and ζ^M = 1 imply orderOf ζ = M
q ≡ -1 mod M swaps u and v under Frobenius
tr = u+v is fixed by q-th power and descends to ZMod q
chosen odd exponents lie in the first half of the cyclic range
trace equality gives equality or reciprocal equality
first-half versus second-half separation proves injectivity
image cardinality supplies the lower seed-count bound
polynomial root count supplies the upper seed-count bound
```

No defensible source correction was identified. Changing the theorem before a
native diagnostic would discard the exact submitted candidate without fixing
an observed defect.

## 6. Exact request

```text
repository = randogelist/attack-on-stokes
commit     = 6b0a46eca1b6f3baf2270be273f8f852c15ffa80
package    = attack-on-primes
target     = +MonsterTheorem.PublicRootWorkCheck:leanArts
worker     = leaner-e-01
```

## 7. Evidence boundary

This audit is static. It does not establish queue pickup, native execution,
Lean elaboration, `FINISHED`, exit code `0`, declaration output, axiom output,
final certification, database admission, binary publication, or A-Tier
promotion. Missing native evidence remains `UNKNOWN`.
