# Euler-product adapter test for FDSN_OZDI_TRANSFER

Target: FDSN_OZDI_TRANSFER.  
Mode: B-Tier.  
Status: exact finite Euler-product representation for monomials; no Dedekind-RH implication.  
CX_01: excluded.

## 1. Each generator is a derivative of the Dedekind zeta of Q

For k>=0 and Re(s)>-2, put

  Z_k(s,u) = ζ(2k+3+s+u).

For Re(2k+3+s+u)>1, the Euler product is absolutely convergent:

  Z_k(s,u) = product_p (1-p^(-(2k+3+s+u)))^(-1).

Then

  ∂_u^m Z_k(s,u)|_(u=0)
    = ζ^(m)(2k+3+s).

Thus every FDSN generator is a parameter derivative of the Dedekind
zeta function ζ_Q=ζ. This is an exact Euler-product lift.

The parameter derivative can be expanded by differentiating the
absolutely convergent Euler product locally uniformly in a smaller
right half-plane. The resulting terms include prime powers, with
weights involving powers of log p.

## 2. Finite monomials have finite products of Euler factors

Let a monomial in the abstract generators be

  M = product_(j=1)^d X_(k_j,m_j).

Introduce independent parameters u_1,...,u_d and define

  Z_M(s;u_1,...,u_d)
    = product_(j=1)^d ζ(2k_j+3+s+u_j).

This has the Euler product

  Z_M(s;u)
    = product_p product_(j=1)^d
        (1-p^(-(2k_j+3+s+u_j)))^(-1).

Differentiating separately in each parameter gives

  [product_j ∂_(u_j)^(m_j)] Z_M(s;u)|_(u=0)
    = product_j ζ^(m_j)(2k_j+3+s)
    = M({ζ^(m)(2k+3+s)}).

Therefore every monomial contribution to F_P(s) has an explicit
finite product of Euler factors. A polynomial P, being a finite
linear combination of monomials, gives a finite linear combination
of such differentiated Euler products.

This is the strongest direct Euler-product adapter currently
established.

## 3. Why this is not generally a Dedekind zeta function

A product of shifted copies of ζ has an Euler product, but its local
factor is generally

  product_j (1-p^(-s-α_j-u_j))^(-1),

with several independent shifts and parameters. It is not generally
the Euler factor of a number field's Dedekind zeta at a single
complex variable. A finite sum of such differentiated products,
which is what a general polynomial P produces, has no Euler product
in general.

Dedekind zeta functions have a rigid Euler factor determined by the
splitting of rational primes into prime ideals. The FDSN polynomial
combination does not automatically have such a splitting law or
nonnegative ideal-counting coefficients.

Thus we have an Euler-product representation term by term, but not
a number-field adapter K_P with ζ_K encoding arbitrary F_P.

## 4. Where Dedekind RH enters — and where it does not

For K=Q, Dedekind RH is classical RH for ζ. It controls the
nontrivial zeros of the factors ζ(2k+3+s+u_j).

At the OZDI evaluation point s=0 and u_j=0, however,

  Re(2k_j+3) >= 3 > 1.

Every Euler product is absolutely convergent and nonzero there.
The derivatives are obtained by differentiating these nonzero
Euler-product factors, but a polynomial combination of their
derivatives can still cancel.

RH zero locations do not prevent such cancellation at a point to the
right of the absolute-convergence boundary. The explicit formula
could give estimates for the prime-power expansions, but to prove
F_P(0) != 0 one would need a lower bound for every nonzero rational
linear combination of the differentiated monomial products. No such
lower bound follows from RH alone.

## 5. A concrete reduced test

For a fixed finite polynomial P:

1. Expand P into its finitely many monomials.
2. Replace each monomial by the parameter-differentiated product
   Z_M(s;u).
3. Expand each local Euler factor into prime powers.
4. Collect the resulting Dirichlet coefficients b_P(n).
5. Ask whether the explicit formula for ζ, under RH, yields a
   lower bound for the complete coefficient sum
      Σ_n b_P(n) = F_P(0).

The obstruction appears at step 5. Prime-power estimates and RH
typically control tails or errors from above; they do not supply a
uniform positive main term for arbitrary signed rational polynomial
combinations.

## 6. Potential refinement: logarithmic Euler coordinates

In the region Re(w)>1,

  log ζ(w) = sum_p sum_(r>=1) p^(-rw)/r.

Its derivatives are

  d^m/dw^m log ζ(w)
    = sum_p sum_(r>=1) (-r log p)^m p^(-rw)/r.

These are prime-power moment sums. The derivatives of ζ itself are
obtained from ζ=exp(log ζ), hence are Bell-polynomial expressions
in the logarithmic derivatives of ζ.

This provides a more direct prime-power coordinate system than the
original integer Dirichlet coefficients. It may be useful to compare
the FDSN prime-coordinate derivations with the logarithmic Euler
coordinates. But the Bell-polynomial transformation does not by itself
prove algebraic independence of their numerical sums.

## 7. Verdict

Established:
- exact parameter-differentiated Euler products for each generator;
- exact finite Euler-product representation for each monomial;
- finite linear-combination representation for every polynomial P;
- logarithmic Euler expansion into prime-power moments.

Not established:
- a number field K_P whose Dedekind zeta equals or controls general F_P;
- an RH-derived lower bound for F_P(0);
- evaluation faithfulness or OZDI.

Dedekind RH remains an optional source of prime-power error estimates,
not a sufficient premise. The remaining WX is unchanged: prove
F_P(0) != 0 for every nonzero finite rational polynomial P.
