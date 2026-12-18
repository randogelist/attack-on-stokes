# Prime-power Bell expansion and the Dedekind-RH barrier

Target: FDSN_OZDI_TRANSFER.  
Mode: B-Tier.  
Status: exact Euler expansion plus obstruction assessment.  
CX_01: excluded.

## 1. Logarithmic derivatives of the Dedekind zeta of Q

For Re(w)>1,

  ζ(w)=product_p (1-p^(-w))^(-1),

and

  log ζ(w)=sum_p sum_(a>=1) p^(-aw)/a.

Let Λ(n) be the von Mangoldt function. Then

  -ζ'(w)/ζ(w)=sum_(n>=1) Λ(n)n^(-w).

For r>=1, define

  L_r(w) = d^r/dw^r log ζ(w).

Termwise differentiation, justified locally uniformly in Re(w)>1,
gives

  L_r(w)=(-1)^r sum_(n>=2) Λ(n)(log n)^(r-1)n^(-w).

Thus the logarithmic derivatives are prime-power moment sums.

## 2. Bell-polynomial representation

Since ζ=exp(log ζ), repeated differentiation yields

  ζ^(m)(w)=ζ(w) B_m(L_1(w),...,L_m(w)),

where B_m is the complete exponential Bell polynomial, with
B_0=1, B_1(x_1)=x_1, B_2(x_1,x_2)=x_1^2+x_2, etc.

For example,

  ζ'(w)=ζ(w)L_1(w),

  ζ''(w)=ζ(w)(L_1(w)^2+L_2(w)),

  ζ'''(w)=ζ(w)(L_1(w)^3+3L_1(w)L_2(w)+L_3(w)).

Consequently, every finite polynomial in odd-zeta derivatives can be
rewritten as a finite polynomial in the values

  ζ(2k+3), L_1(2k+3),...,L_M(2k+3)

for finitely many k and M.

This is an exact prime-power-coordinate representation.

## 3. What the expansion says about RH

The generalized von Mangoldt coefficients Λ(n) are supported on prime
powers. RH gives strong estimates for their summatory functions and
weighted prime sums through the explicit formula.

The Bell-polynomial representation therefore provides a legitimate
place where RH estimates could enter: estimates for the L_r(w), their
truncated prime-power sums, and their tails.

But every evaluation point w=2k+3 lies in Re(w)>1, where the Euler
products and all these differentiated series converge absolutely.
The critical-line zero information is indirect input to estimates of
the tails; it does not create a zero-free or algebraic-independence
theorem for arbitrary polynomial combinations of these values.

A polynomial P may have mixed-sign coefficients, so positivity of
individual prime-power terms or positivity of sign-normalized
ζ-derivatives does not prevent cancellation in P.

## 4. A decisive lower-bound test: the ζ(3) singleton

The target includes the index (k,m)=(0,0), namely ζ(3). Therefore
FDSN_OZDI_TRANSFER would imply

  ζ(3) is transcendental over Q.

Apéry's theorem proves that ζ(3) is irrational, but its
transcendence is a famous open problem. In particular, proving
nonvanishing of every nonzero rational polynomial in all the target
values includes proving nonvanishing of every nonzero rational
polynomial in ζ(3) alone.

Thus any proposed Dedekind-RH route must, at minimum, explain how
Dedekind RH yields transcendence of ζ(3). No such implication is
provided by the standard Dedekind explicit formula or the usual RH
prime-counting estimates.

This does not prove that Dedekind RH cannot imply the target. It
identifies the strength of the required consequence and prevents
mistaking an upper bound for prime-counting errors for a transcendence
measure.

## 5. What a quantitative RH route would need

For a fixed nonzero rational polynomial P, write

  P({ζ^(m)(2k+3)}) = A_P.

A truncation at prime powers up to x may give

  A_P = S_P(x) + E_P(x),

where E_P(x) is a tail controlled using prime-power estimates.

To prove A_P != 0, one needs

  |S_P(x)| > |E_P(x)|.

RH can potentially improve an upper bound for |E_P(x)|. It does not
supply the lower bound for |S_P(x)|. For arbitrary P, S_P(x) can
exhibit cancellation, and rational coefficients have no fixed height
or degree bound in the universal statement.

A conditional finite certificate is possible for a fixed P if a
rigorous finite computation establishes the displayed strict
inequality. This does not yield a uniform proof for every P.

A universal RH-based proof would require a new Diophantine lower bound
for these polynomial values, with dependence on degree, coefficient
height, and support. That is substantially stronger than the standard
explicit-formula consequences of Dedekind RH.

## 6. Current conclusion

Established:
- exact prime-power expansion of logarithmic derivatives;
- exact Bell-polynomial representation of ζ derivatives;
- a finite prime-power coordinate representation for every fixed
  polynomial P;
- the target necessarily includes transcendence of ζ(3).

Not established:
- a Dedekind-RH-derived lower bound for P-values;
- transcendence of ζ(3);
- universal OZDI.

Dedekind RH remains a possible source of effective tail estimates, but
a separate Diophantine noncancellation theorem is indispensable.
