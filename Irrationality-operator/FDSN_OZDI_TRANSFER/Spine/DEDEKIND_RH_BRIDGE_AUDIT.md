# FDSN_OZDI_TRANSFER and Dedekind RH — bridge audit

Target: FDSN_OZDI_TRANSFER.  
Mode: B-Tier.  
Status: literature-standard structural comparison; no implication claimed.  
CX_01: excluded.

## 1. The two analytic objects

For a finite rational polynomial P in the odd-zeta derivative generators,
write

  F_P(s)=P({ζ^(m)(2k+3+s)}),
  F_P(s)=Σ_(n>=1) b_P(n)n^(-s).

The coefficient sequence b_P is obtained by finite sums and Dirichlet
convolutions of

  a_(k,m)(n)=(-log n)^m/n^(2*k+3).

It is generally signed and need not be multiplicative.

For a number field K, the Dedekind zeta function is

  ζ_K(s)=Σ_(𝔞≠0) (N𝔞)^(-s)
        = product_𝔭 (1-(N𝔭)^(-s))^(-1),

with nonnegative integer ideal-counting coefficients and an Euler
product over prime ideals. Dedekind RH asserts that every nontrivial
zero of ζ_K has real part 1/2.

These are different classes of Dirichlet series.

## 2. Immediate arithmetic overlap

For K=Q, ζ_K=ζ. Thus universal Dedekind RH includes classical RH.

The logarithmic derivative is

  -ζ_K'(s)/ζ_K(s)
    = Σ_(n>=1) Λ_K(n)n^(-s),

where Λ_K is the generalized von Mangoldt coefficient, supported on
prime-power norms and nonnegative. Its explicit formula relates prime
ideal counting to the zeros of ζ_K.

This gives a possible source of prime-distribution estimates, but the
coefficients Λ_K(n) are not the FDSN coefficients a_(k,m)(n) or the
general polynomial-convolution coefficients b_P(n).

## 3. Why Dedekind RH does not directly close the OZDI endpoint

The OZDI value is

  F_P(0)=P({ζ^(m)(2k+3)}).

Every generator series is already absolutely convergent at s=0; the
arguments 2k+3 lie strictly to the right of 1. The classical and
Dedekind RH zero-location assertions concern the critical strip, not
these absolutely convergent values.

Moreover:

1. RH supplies zero locations and consequent upper bounds for prime
   sums; it does not generally supply lower bounds preventing a
   prescribed signed Dirichlet series from having value zero at a
   particular point.
2. b_P is generally not multiplicative and has no established Euler
   product. It is therefore not the coefficient sequence of a
   Dedekind zeta function merely because it is built from zeta
   derivatives.
3. Germ nonvanishing of F_P and zero-location information for ζ_K do
   not imply F_P(0) != 0.
4. The FDSN prime-coordinate independence already proves the relevant
   finite prime-vector separation by an elementary asymptotic argument;
   Dedekind RH is not needed for that step.

Thus neither Dedekind RH nor classical RH alone currently implies
FDSN_OZDI_EVALUATION_FAITHFULNESS.

## 4. Potential indirect bridge: a Dedekind explicit-formula majorant

A legitimate research route would be to derive, for the special
coefficient sequences b_P, an identity or estimate of the form

  Σ_(n<=x) b_P(n) W(n)
    = Main_P(x) + ZeroContribution_K(P,x) + Error_P(x),

where the zero contribution is expressible through zeros of one or more
Dedekind zeta functions.

Under Dedekind RH, one could then estimate the zero contribution.
To prove OZDI, however, the resulting estimate must force

  Σ_n b_P(n) != 0

for every nonzero rational polynomial P.

A mere upper bound for the error is insufficient. One needs a
quantitative lower bound or a sign/dominance statement for the main
term, uniformly for all nonzero P of finite support.

No such explicit-formula representation or lower bound has been
constructed.

## 5. Possible Euler-product adapter

To use Dedekind RH more directly, one would need a representation of
the FDSN-generated functions in terms of Dedekind zeta functions,
for example

  F_P(s) = H_P(s) product_j ζ_(K_j)(α_j s+β_j)^(c_j),

or a controlled logarithmic-derivative/linear-combination analogue,
with H_P known to be nonvanishing at the target point.

This is only a specification of what an adapter would need to prove.
For general P, no such representation is known. In particular, the
signed convolution coefficients b_P do not automatically satisfy the
multiplicativity and positivity constraints of ideal-counting
coefficients.

## 6. A useful negative test

Any proposed Dedekind-RH bridge should answer:

1. Which number field K is attached to a given finite polynomial P?
2. What exact identity relates F_P to ζ_K or its logarithmic derivative?
3. How are the coefficients b_P recovered from ideal norms or prime
   ideals?
4. Why does the RH zero estimate yield a lower bound at s=0 rather than
   only an upper bound on summatory error?
5. Why is the bound uniform over arbitrary rational coefficients and
   finite supports?

If these questions have no answers, the proposed link is only an
analogy between two prime-based constructions.

## 7. Current decision

Keep Dedekind RH as an optional analytic provider, not as a premise of
FDSN_OZDI_TRANSFER.

The direct singular endpoint remains

  FDSN_OZDI_EVALUATION_FAITHFULNESS:
    P != 0 => P({ζ^(m)(2k+3)}) != 0.

A Dedekind-RH route becomes substantive only after an explicit
FDSN-to-Dedekind Euler-product or explicit-formula adapter is proved,
together with a lower-bound mechanism at the evaluation point.

No CX_01, RH, or Dedekind RH premise is introduced. No endpoint is
promoted.
