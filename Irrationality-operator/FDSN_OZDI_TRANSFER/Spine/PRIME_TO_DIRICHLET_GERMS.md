# Prime-coordinate to Dirichlet-germ transfer

Parent: FDSN_ARITHMETICS.  
Consumer: FDSN_OZDI_TRANSFER.  
Status: B-Tier derivation of the germ-level portion; no numerical-value
independence claim.

## 1. Finite prime-vector independence

Fix a finite set F of distinct pairs (k,m) with k,m >= 0. Suppose

  sum_((k,m) in F) c_(k,m) (-log p)^m / p^(2k+3) = 0

for every prime p.

Assume some coefficient is nonzero. Let k0 be the least k for which
c_(k,m) != 0 for some m, and let m0 be the largest m with
c_(k0,m) != 0. Multiply the identity by p^(2*k0+3). Then

  Q(log p) + R(p) = 0,

where

  Q(t) = sum_m c_(k0,m)(-t)^m

is a nonzero polynomial of degree m0, and, for some finite M and constant
C depending only on the chosen finite relation,

  |R(p)| <= C (1+log p)^M / p^2.

As p tends to infinity through primes, R(p) tends to zero. A nonzero
polynomial Q(t) cannot satisfy Q(log p) -> 0 along an unbounded sequence:
if Q is nonconstant its modulus tends to infinity along positive real t;
if Q is a nonzero constant its modulus is fixed and positive. Contradiction.

Therefore the finite prime-coordinate vectors are linearly independent
over C.

## 2. Apply the FDSN criterion

For each (k,m), define the arithmetic function

  a_(k,m)(n) = (-log n)^m / n^(2*k+3).

Its prime restriction is exactly the vector in §1. The FDSN prime
coefficient criterion therefore gives

  AlgebraicIndependent_C (a_(k,m))_(k,m)

inside the Dirichlet-convolution algebra. Algebraic independence of an
infinite family means that every finite subfamily is algebraically
independent.

This step uses the FDSN criterion in its native algebra. It is not yet a
statement about complex numbers.

## 3. Dirichlet-series transform

For Re(s)>1- (2k+3), define

  D(a_(k,m))(s) = sum_(n>=1) a_(k,m)(n) n^(-s).

Termwise differentiation of the absolutely locally uniformly convergent
Dirichlet series for zeta gives

  D(a_(k,m))(s) = ζ^(m)(2k+3+s).

For any finite polynomial expression Q in finitely many a_(k,m), the
Dirichlet-series transform is multiplicative:

  D(f*g) = D(f) D(g).

This follows from absolute convergence and the Cauchy product; the
coefficient at n is the finite divisor sum defining Dirichlet convolution.

The transform is injective on Dirichlet series converging in a common
right half-plane. If D(f)(s)=0 there, uniqueness of Dirichlet-series
coefficients implies f(n)=0 for every n.

Consequently, a nonzero polynomial Q in the arithmetic functions cannot
map to the identically zero analytic Dirichlet-series germ. Hence the
functions

  s ↦ ζ^(m)(2k+3+s)

are algebraically independent over C as analytic germs on a common
right half-plane (and on any connected continuation domain on which the
same germs are defined).

## 4. Evaluation at s=0 is a separate problem

The previous conclusion says that for nonzero Q,

  G_Q(s) = Q( {ζ^(m)(2k+3+s)} )

is not identically zero.

It does not say G_Q(0) != 0. A nonzero holomorphic function can have a
zero of positive finite order at s=0. Thus the implication

  germ algebraic independence
      -> algebraic independence of values at s=0

is invalid without an additional theorem.

The value statement G_Q(0) != 0 for every nonzero rational polynomial Q
is precisely the finite-subfamily OZDI assertion. It cannot be used as
the transfer lemma without making the argument circular.

## 5. Required additional mechanism

A valid FDSN_OZDI_TRANSFER proof must use additional information beyond
the injective Dirichlet-series transform. The intended prime-witness
route starts from a hypothetical value relation, forms its evaluated
gradient, and uses the prime-coordinate independence from §1 to obtain
a nonzero prime witness.

The remaining analytic step must then show, from the value relation and
the FDSP2/FDSN structure alone, that every coefficient of the associated
Dirichlet-gradient sequence vanishes. It must not assume:

- injectivity of evaluation at s=0;
- nonvanishing of G_Q(0);
- the excluded CX_01 admission;
- that a nonzero germ is nonzero at every point;
- that prime derivations automatically descend through a scalar
  evaluation character.

This analytic receiver is the sole active WX in
FDSN_OZDI_TRANSFER_B-TIER.txt.
