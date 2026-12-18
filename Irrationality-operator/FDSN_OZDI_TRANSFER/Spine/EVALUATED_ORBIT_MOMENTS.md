# Evaluated orbit as a Dirichlet moment sequence

Target: FDSN_OZDI_TRANSFER.  
Mode: B-Tier.  
Status: exact analytic reduction; no numerical nonvanishing conclusion.  
CX_01: excluded.

## 1. Coefficient sequence of a polynomial expression

For each generator

  a_(k,m)(n)=(-log n)^m/n^(2*k+3),

the weighted sequence belongs to ℓ¹_σ for every σ>-2, where

  ||f||_(1,σ)=sum_n |f(n)| n^(-σ).

This weighted ℓ¹ space is a convolution Banach algebra because

  ||f*g||_(1,σ) <= ||f||_(1,σ)||g||_(1,σ).

Let P be a finite polynomial over Q in the generators. Under the
Dirichlet-convolution substitution, it determines a coefficient sequence
b_P in the weighted convolution algebra. Its Dirichlet transform is

  G_P(t)=sum_(n>=1) b_P(n)n^(-t)
        =P({ζ^(m)(2*k+3+t)}).

The series converges absolutely and locally uniformly on Re(t)>-2.
For every fixed r, termwise differentiation is valid on compact subsets
of that half-plane and gives

  G_P^(r)(0)=sum_n b_P(n)(-log n)^r.

Thus the evaluated orbit sequence is exactly the logarithmic moment
sequence of the coefficient sequence b_P:

  c_r(P)=sum_n b_P(n)(-log n)^r.

## 2. What zero propagation would mean in moment language

The hypothetical numerical relation is

  c_0(P)=sum_n b_P(n)=0.

The desired propagation would assert

  c_0(P)=0 => c_r(P)=0 for every r>=1.

In moment language, it says that a complex discrete measure

  μ_P=sum_n b_P(n) δ_(log n)

with total mass zero must have every logarithmic moment zero.

This is not true for general complex measures. For example,
μ=δ_(log 2)-δ_(log 3) has total mass zero but first moment
log 2-log 3 != 0.

That example is not claimed to arise from a polynomial P in the
specific odd-zeta generators. It demonstrates that total-mass
cancellation alone cannot supply the propagation step.

## 3. What all-moment vanishing does give

If c_r(P)=0 for every r>=0, then every Taylor coefficient of G_P at
zero vanishes. Since G_P is holomorphic on Re(t)>-2, it follows that
G_P is identically zero on that connected half-plane.

Uniqueness of Dirichlet-series coefficients then gives b_P(n)=0 for
every n. Since the abstract arithmetic generators are algebraically
independent by the FDSN prime-coordinate criterion, P must be the
zero polynomial.

This recovers the valid implication:

  all logarithmic moments vanish
    => zero Dirichlet coefficient sequence
    => P=0.

It does not establish that the zeroth moment alone forces all moments.

## 4. Quantitative information available without propagation

For any 0<ρ<2, Cauchy's estimate applied on the circle |t|=ρ gives

  |c_r(P)|/r! <= sup_(|t|=ρ)|G_P(t)| / ρ^r,

provided the circle lies in Re(t)>-2. Equivalently,

  |c_r(P)| <= r! M_ρ(P) ρ^(-r),

where M_ρ(P)=sup_|t|=ρ |G_P(t)|.

This is an upper bound on the moment sequence. It is not a recurrence
and gives no implication from c_0=0 to c_1=0.

## 5. Recurrence test

A finite-order recurrence

  c_(r+d)=sum_(j<d) q_(r,j)c_(r+j)

would propagate d consecutive zero moments. Such a recurrence would
normally arise from a finite-dimensional differential equation for G_P
or a finite-rank relation among the logarithmic support values.

But the Dirichlet support is generally infinite. The free shift-orbit
lemma already rules out a finite-dimensional invariant space before
evaluation. No finite-order differential equation for G_P has been
derived after evaluation either.

One possible route is to prove a special differential equation for
G_P using the prime-coordinate covariance. However, the existing
commutator [A,D_p]=(log p)D_p only describes the source algebra and
does not produce a scalar ODE for G_P.

## 6. Refined conclusion

The propagation problem is now an explicit moment problem:

  Given b_P arising from a rational polynomial in the special sequences
  a_(k,m), does
      sum_n b_P(n)=0
  force
      sum_n b_P(n)(log n)^r=0 for all r>=1?

No general moment theorem gives this. Any proof must use special
arithmetic constraints on b_P beyond weighted ℓ¹ membership and
prime-coordinate linear independence.

The exact analytic facts are closed on paper. The special arithmetic
moment-rigidity statement remains the sole WX.
