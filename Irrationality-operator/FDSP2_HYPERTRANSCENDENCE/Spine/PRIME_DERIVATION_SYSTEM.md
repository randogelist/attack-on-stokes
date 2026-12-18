# FDSN_ARITHMETICS — prime-coordinate derivation system

Canonical node name: `FDSN_ARITHMETICS`.
Parent package: `FDSP2_HYPERTRANSCENDENCE`.

## A-Tier status — verified core

The core endpoint is A-Tier by inclusion in the native-verified
`FDSP2_HYPERTRANSCENDENCE` dependency closure.

Evidence:
- Native worker: `leaner-e-01`.
- Parent request: `fdsp2-hyper-1bf004de-e01-r3`.
- Verified source revision: `c82cc4f4`.
- Native result: R4 PASS, exit code 0; 3,744 compiler jobs.
- Parent `main.lean` and `Spine/Field.lean` passed.
- The exact source files for `PrimeLeibniz.lean`, `PrimeCriterion.lean`,
  `Family.lean`, `Field.lean`, and `main.lean` were compared against
  the verified revision and are unchanged on current `main`.

The import chain is:

```
main.lean
  -> Spine.Field
      -> Spine.Family
          -> Spine.PrimeCriterion
              -> Spine.PrimeLeibniz
```

Thus the verified scope includes the prime derivation construction,
Leibniz identity, coefficient extraction, polynomial chain rule,
prime-coefficient relation elimination, and the algebraic-independence
criterion as used by the FDSP2 family theorem.

**Scope restriction:** the A-Tier designation applies to this verified
core and its use in the FDSP2 theorem. It does not automatically certify
every additional explanatory statement in this document. In particular,
the standalone formal-series isomorphism, commutation theorem for all
`D_p`, and common-kernel characterization are not separately claimed as
Lean-verified endpoints here unless their own formal declarations and
evidence are identified.

The parent R4 pass is a native work pass, not by itself final certification,
database admission, or publication certification. The separate axiom audit
and final certification remained outstanding in the parent record.

## Role

Prime-coordinate arithmetic derivations and the algebraic-independence
criterion.


Status: A-Tier verified core within the FDSP2_HYPERTRANSCENDENCE R4 native dependency closure. The additional explanatory extensions below are not all separately Lean-verified; see the scoped evidence record in §0.

## 1. Dirichlet convolution as a prime-coordinate power-series algebra

Let P be the set of primes. For n >= 1 write

  n = product_p p^(v_p(n)),

where only finitely many exponents are nonzero. Let e_p denote the
multi-index supported at p with value one, and let delta_n be the arithmetic
function supported at n with value one.

Dirichlet convolution satisfies

  delta_m * delta_n = delta_(mn).

Thus the multiplicative monoid of positive integers is the free commutative
monoid on the primes. An arithmetic function f corresponds to the formal
coefficient family

  F_f(X) = sum_(n>=1) f(n) X^(nu(n)),
  X^(nu(n)) = product_p X_p^(v_p(n)).

The coefficient of each monomial is arbitrary. Multiplication is defined
coefficientwise by the finite divisor convolution: for fixed n there are
only finitely many pairs (a,b) with ab=n. This is the formal power-series
algebra on the prime-indexed variables, interpreted as series indexed by
the free commutative monoid of finite-support exponent vectors.

Under this correspondence, Dirichlet convolution is multiplication and
delta_n corresponds to X^(nu(n)).

## 2. Euler derivations and shifted partial derivatives

For each prime p define the Euler operator

  E_p(f)(n) = v_p(n) f(n).

Since v_p(ab)=v_p(a)+v_p(b), for every n,

  E_p(f*g)(n)
    = sum_(ab=n) (v_p(a)+v_p(b)) f(a)g(b)
    = (f*E_p(g))(n) + (E_p(f)*g)(n).

Hence E_p is a derivation.

Let delta_p be the point mass at p. Define D_p by

  D_p(f)(n) = v_p(pn) f(pn)
            = (1 + v_p(n)) f(pn).

The key shift identity is

  delta_p * D_p(f) = E_p(f).

Indeed, (delta_p*h)(pn)=h(n), and (delta_p*h)(m)=0 if p does not
divide m.

Now compute

  delta_p * D_p(f*g)
    = E_p(f*g)
    = f*E_p(g) + E_p(f)*g
    = delta_p * (f*D_p(g) + D_p(f)*g).

Convolution by delta_p is injective: evaluating at pn recovers the
coefficient at n. Cancelling it gives

  D_p(f*g) = f*D_p(g) + D_p(f)*g.

Thus D_p is a C-linear derivation.

On monomials,

  D_p(delta_n) = v_p(n) delta_(n/p),

with the expression understood as zero when p does not divide n. Under
the prime-coordinate power-series correspondence this is exactly

  D_p = partial / partial X_p.

This explains the product rule conceptually: it is the ordinary formal
partial-derivative rule in the prime coordinates.

## 3. Commutativity and common constants

Because the D_p are formal partial derivatives,

  D_p D_q = D_q D_p

for all primes p,q.

Their common kernel is exactly the scalar arithmetic functions:

  intersection_p ker(D_p) = C delta_1.

For the nontrivial direction, suppose D_p(f)=0 for every prime p. Given
n>1, choose p dividing n. Then

  0 = D_p(f)(n/p) = v_p(n) f(n),

so f(n)=0. The coefficient f(1) is unrestricted. Conversely every
multiple of delta_1 is killed by every D_p.

This is a common-constant statement for the family of derivations on the
arithmetic-function algebra. It is not, without a separate argument, a
claim about the constant field of an arbitrary fraction field or of the
FDSP2 germ field.

## 4. Prime-coefficient algebraic-independence criterion

Let I be any index type and let f_i be arithmetic functions. Suppose the
prime-coordinate vectors

  v_i : P -> C,   v_i(p) = f_i(p),

are linearly independent over C; that is, for every finite subset J of I,

  sum_(i in J) c_i f_i(p) = 0 for all primes p
  implies c_i=0 for all i in J.

Then the family (f_i) is algebraically independent over C in the
Dirichlet-convolution algebra.

### Proof for a finite family

Take f_1,...,f_m and suppose

  P(f_1,...,f_m)=0

for a polynomial P in C[T_1,...,T_m].

For each prime p, apply D_p. The derivation chain rule gives

  sum_i (partial_i P)(f_1,...,f_m) * D_p(f_i) = 0.       (1)

Set g_i=(partial_i P)(f_1,...,f_m).

We prove by strong induction on n that g_i(n)=0 for every i.

Assume g_i(d)=0 whenever d<n. Evaluate (1) at n. By the definition of
Dirichlet convolution,

  0 = sum_i sum_(d|n) g_i(d) D_p(f_i)(n/d).

All proper divisors d<n vanish by induction. The only remaining term is
d=n:

  0 = sum_i g_i(n) D_p(f_i)(1)
    = sum_i g_i(n) f_i(p).

This holds for every prime p. Linear independence of the prime-coordinate
vectors forces g_i(n)=0 for each i. The base case n=1 is the same
calculation, with no proper-divisor terms.

Therefore g_i=0 as arithmetic functions for every i.

It follows that every evaluated partial derivative of P vanishes.
Apply the same argument to the partial-derivative polynomials, or use
characteristic zero and polynomial-degree descent, to conclude that P is
constant. Since P(f_1,...,f_m)=0, that constant is zero.

There is no nonzero polynomial relation, proving algebraic independence.
For an arbitrary index type, every polynomial relation involves only
finitely many indices, so the finite result gives the full family.

## 5. Exact repository realization

The current source implements this chain as follows.

| Source | Mathematical responsibility |
|---|---|
| `Spine/PrimeLeibniz.lean` | Constructs the prime mass, Euler operator, shifted derivation D_p, cancellation lemma, product rule, and coefficient extraction D_p(f)(1)=f(p). |
| `Spine/PrimeCriterion.lean` | Proves the derivation chain rule for multivariate polynomials, strong-induction coefficient elimination, polynomial-degree descent, and algebraic independence from prime-coordinate linear independence. |
| `Spine/PrimeBoundary.lean` | Establishes prime-frequency extraction by normalized Abel averages on unit residue classes. |
| `Spine/Family.lean` | Proves linear independence of the prime coefficient vectors for the FDSP2 row family, applies the criterion, and transfers the resulting independence to right-half-plane germs. |
| `Spine/Field.lean` | Passes from the generated germ algebra to its fraction field after proving the generated algebra is a domain. |

The FDSP2 row family has two kinds of entries: deformed jet rows and
ordinary coordinate/shifted L-derivative rows. The prime-boundary argument
first removes the fixed twist on a suitable unit residue class, separates
the jet modes, and then uses the remaining unit classes to separate the
ordinary rows. This supplies the hypothesis of the prime-coefficient
criterion.

The resulting route is:

  prime-frequency separation
       -> linear independence of prime coefficient vectors
       -> prime-coordinate derivation criterion
       -> algebraic independence in the convolution algebra
       -> Dirichlet-series/germ transfer
       -> FDSP2 germ-family independence.

## 6. What this does not establish

The derivations D_p are derivations of the Dirichlet-convolution algebra.
They are not the ordinary derivation d/dz on C(z), and the variables X_p
are prime-coordinate formal variables, not the numerical inputs z_i of
classical Schanuel.

In particular, the common-kernel result above does not identify the
constant field of the FDSP2 fraction field, nor does the criterion alone
prove algebraic independence of exp(z_1),...,exp(z_n) for arbitrary
algebraic numbers z_i.

A Schanuel application still needs an explicit structure-preserving map
from the prime-coordinate differential algebra to a differential-algebraic
setting containing the relevant exponential observations, together with a
proved relative-transcendence-degree transfer. No such map is currently
provided by these files.

## 7. Research bridge to classical Schanuel

The precise next question is not simply whether the prime derivations
commute; they do. It is whether a suitable differential-algebraic
representation can preserve:

1. the prime-coordinate derivations or a controlled subfamily of them;
2. the relevant common constant field;
3. the coefficient extraction that detects algebraic relations;
4. the relative transcendence degree over the field generated by the
   prescribed input tuple;
5. the ordinary exponential equation y'=y after transfer.

A positive result would turn the FDSP2 prime-derivation mechanism into a
candidate relative-rank tool. A negative result would still clarify that
this mechanism proves functional independence in its native convolution
algebra but does not directly bridge to classical Schanuel.

## 8. Evidence status

This document records an on-paper derivation of the abstract
prime-coordinate criterion and explains the existing source dependency.
The Lean files are source candidates; no native compilation, worker result,
kernel verification, or final certification is claimed here.
