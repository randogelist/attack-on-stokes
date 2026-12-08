# MONSTER_THEOREM — CONCRETE PROOF SPINE

Branch: `main`  
Target: `MonsterTheorem.MONSTER_THEOREM`  
Status: `B_TIER_DERIVATION_MATCHING_PREPARED_LEAN_SOURCE`

This document records the concrete mathematical argument implemented in
`MonsterTheorem.lean`. It concerns the polynomial seed-conversion theorem, not
the separate generic `FactorExtrema.Monster` five-gate receiver.

## 1. Trace iterates

For a commutative field, define

```text
T_0(x)     = x,
T_{k+1}(x) = T_k(x)^2 - 2.
```

The source implements this as `traceIter`. Its two basic identities are

```text
T_{i+j}(x) = T_j(T_i(x))
```

and, for every polynomial `F`,

```text
deg(T_k(F)) = 2^k deg(F).
```

In particular,

```text
deg(T_k(X)) = 2^k.
```

Therefore the depth-`k` seed fibre

```text
S_k(K) = {x in K : T_k(x) = 0}
```

has cardinality at most `2^k` over every field `K`.

Lean declarations:

```text
traceIter_add
map_traceIter
eval_traceIter
degree_traceIter
degree_seedPolynomial
seedSet_card_upper
```

## 2. Reciprocal-pair parametrization

If `u v = 1`, then induction on `k` gives

```text
T_k(u + v) = u^(2^k) + v^(2^k).
```

The cancellation in the induction step is exactly

```text
2 u^(2^k) v^(2^k) - 2 = 0.
```

Consequently, if

```text
u^(2^(k+1)) = -1,
```

then

```text
T_k(u + u^(-1)) = 0.
```

Lean declarations:

```text
traceIter_pair
trace_zero
```

## 3. Exact seed count over a prime field

Let `q` be an odd prime and assume

```text
2^(k+2) divides q+1.
```

Set

```text
B = 2^k,
H = 2^(k+1),
M = 2^(k+2).
```

Work first in an algebraic closure of `F_q`. Choose `zeta` satisfying

```text
zeta^H = -1.
```

The source proves that `zeta` has exact order `M`. The divisibility hypothesis
then implies

```text
zeta^(q+1) = 1.
```

For `i = 0,...,B-1`, define the odd exponent

```text
a_i = 2i+1,
```

and the reciprocal pair

```text
u_i = zeta^(a_i),
v_i = zeta^(M-a_i) = u_i^(-1).
```

Because every `a_i` is odd,

```text
u_i^H = -1,
```

so

```text
T_k(u_i+v_i) = 0.
```

### 3.1 Descent to `F_q`

From `zeta^(q+1)=1`, Frobenius swaps each reciprocal pair:

```text
u_i^q = v_i,
v_i^q = u_i.
```

Hence its trace is fixed:

```text
(u_i+v_i)^q = u_i+v_i.
```

The prime-subfield characterization then supplies a unique element of `ZMod q`
representing that trace.

### 3.2 Distinctness

For reciprocal pairs, equality of traces gives the quadratic alternative

```text
u_i+u_i^(-1) = u_j+u_j^(-1)
    -> u_i = u_j or u_i = u_j^(-1).
```

The first alternative forces `a_i=a_j` modulo `M`, and the selected exponent
interval forces `i=j`. The inverse alternative would identify an exponent in
the first half of the cyclic group with its complementary exponent in the
second half, which the chosen ranges exclude.

Thus the construction gives at least `B=2^k` distinct roots in `F_q`. The
polynomial degree upper bound gives at most `2^k`, hence

```text
|S_k(F_q)| = 2^k.
```

Lean declarations:

```text
reciprocal_trace_eq
fixed_in_base
seedSet_card_of_torus
```

## 4. Mersenne specialization

Let

```text
q = mersenne p = 2^p - 1
```

and assume `[Fact q.Prime]` with `3 <= p`. Then

```text
q+1 = 2^p.
```

For every `2 <= r <= p`, the required divisibility holds at depth `r-2`:

```text
2^((r-2)+2) = 2^r divides 2^p = q+1.
```

Therefore

```text
|S_(r-2)(ZMod (mersenne p))| = 2^(r-2).
```

In particular, at full source depth,

```text
|S_(p-2)(ZMod (mersenne p))| = 2^(p-2).
```

Lean declaration:

```text
mersenne_seedSet_card
```

## 5. Generic full-fibre degree bound

Let `K` be a field. Suppose

```text
n <= k,
|S_k(K)| = 2^k,
deg(F) > 0,
F maps every point of S_k(K) into S_n(K).
```

Every source seed is then a root of the composed polynomial `T_n(F)`. Since

```text
deg(T_n(F)) = 2^n deg(F),
```

root counting yields

```text
2^k <= 2^n deg(F).
```

Cancelling the positive factor `2^n` gives

```text
2^(k-n) <= deg(F).
```

Lean declarations:

```text
card_successful_inputs_le
degree_lower_of_full_fibre
```

## 6. Concrete polynomial lower bound

Use

```text
k = p-2,
n = r-2.
```

The Mersenne seed count discharges the full-fibre cardinality input, and

```text
(p-2) - (r-2) = p-r.
```

Therefore every positive-degree polynomial converter satisfying the universal
seed-map condition obeys

```text
2^(p-r) <= deg(F).
```

This is the concrete root:

```text
MonsterTheorem.MONSTER_THEOREM
```

The map hypothesis is a converter-correctness premise. It is not equivalent to
the degree lower-bound conclusion and is not supplied by the theorem itself.

## 7. Arithmetic-circuit transfer

The circuit syntax uses input, constants, addition, subtraction, and
multiplication. Multiplication depth is the maximum number of multiplication
nodes on a root-to-leaf path.

Induction on circuits proves

```text
deg(c.polynomial) <= 2^(c.mulDepth).
```

Addition and subtraction preserve the maximum child bound. At a multiplication
node, both child degrees are bounded by `2^m`, where `m` is the larger child
depth, so their sum is bounded by

```text
2^m + 2^m = 2^(m+1).
```

Combining this with the polynomial theorem gives

```text
p-r <= c.mulDepth.
```

Lean declarations:

```text
Circuit.degree_le
MONSTER_THEOREM_CIRCUIT
```

Any straight-line realization has at least as many multiplication gates as its
multiplication depth, so the depth bound also gives the corresponding gate-count
lower bound within this model.

## 8. Sharpness

The circuit `Circuit.iterate (p-r)` computes

```text
T_(p-r)(X)
```

with multiplication depth exactly `p-r`. If `x` is a full-depth source seed,
then composition gives

```text
T_(r-2)(T_(p-r)(x))
  = T_((p-r)+(r-2))(x)
  = T_(p-2)(x)
  = 0.
```

Thus the lower bound is attained exactly.

Lean declarations:

```text
optimal_polynomial
Circuit.iterate_depth
Circuit.iterate_polynomial
MONSTER_THEOREM_SHARP
```

## 9. Additional quantitative consequences

The source also proves:

```text
partial_circuit_bound
MONSTER_THEOREM_TOTAL_DEPTH
MONSTER_THEOREM_PARTIAL_CIRCUIT
```

These record the combined conversion/verification-depth obstruction and the
loss in successful seeds when a circuit uses fewer than `p-r` multiplication
layers.

## 10. Scope and nonclaims

The theorem applies to:

```text
- a prime Mersenne modulus supplied as an ordinary hypothesis;
- universal conversion of the full source seed fibre;
- positive-degree polynomial converters;
- division-free, single-input arithmetic circuits.
```

It does not establish lower bounds for:

```text
- arbitrary integer algorithms;
- circuits with division or rational functions;
- branching algorithms;
- algorithms required to work on only one selected seed;
- modulus-specific seed search.
```

No computational-complexity claim outside this explicit model is part of the
A-Tier target.

## 11. Evidence boundary

The matching Lean source and direct work-check are prepared. The exact worker-1
request is published separately. This document is a mathematical derivation and
source map only. It is not native execution evidence, final certification,
database admission, or binary publication.
