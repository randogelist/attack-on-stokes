# ROYAL_COURT_HVR_RESOLVENT_JET_INDEPENDENCE

**Parent:** ROYAL_COURT_KING_GP_HVR_EXACT_CARRIER
**Related:** FDSP2_GP_HVR_GRAM_PENCIL
**Status:** exact transform identities; algebraic-independence consequence conditional on the frozen Royal Court theorem.
**Scope:** Taylor-jet values of HVR resolvents over the original countable field K. No differential-algebraic independence over C(z) is asserted.

## 1. Code-dependent positive matrix measure

For an admissible FRONTDOOR code c, let
  t_n=n^(-2),
  p_c(n)=W_c(n)n^(-3),
  u_n=(χ_0(n),χ_1(n),...,χ_q(n))ᵀ,

where χ₀ is the modulus-one trivial character. Define
  M_c=Σ_(n≥1) p_c(n)u_nu_n* δ_(t_n).

For every Borel set E⊂[0,1], M_c(E) is positive semidefinite. Its moments
  A_r(c)=∫t^r dM_c(t)
are finite positive semidefinite matrices. The principal-column entries are
  A_r(c)_(i,0)
    =Σ_n p_c(n)n^(-2r)χ_i(n)
    =Σ_n W_c(n)χ_i(n)n^(-2r-3).

For Royal Court index (χ_i,k), put r=k-1. Then
  A_(k-1)(c)_(i,0)
    =Σ_n W_c(n)χ_i(n)n^(-2k-1)
    =F_(χ_i,k)(x_b(c)).

This is the exact KH01/KH05 coordinate identity.

## 2. Matrix Herglotz transform and its germ at infinity

For z∈ℂ\\[0,1], define
  G_c(z)=∫_(0,1) (t-z)^(-1)dM_c(t).

For |z|>1, the geometric expansion converges uniformly on the support:
  G_c(z)
    =-Σ_(r≥0) A_r(c) z^(-r-1).

Introduce w=1/z and the analytic matrix germ
  J_c(w)=-G_c(1/w)/w,  |w|<1.

Then
  J_c(w)=Σ_(r≥0) A_r(c)w^r,
and for every r≥0,
  J_c^(r)(0)=r! A_r(c).

In particular, for every primitive character χ_i and k≥1,
  [J_c^(k-1)(0)]_(i,0)/(k-1)!
    =F_(χ_i,k)(x_b(c)).

The sign and normalization are fixed by the definition
  G_c(z)=∫(t-z)^(-1)dM_c(t).

## 3. Transport of Royal Court algebraic independence

Assume the frozen Royal Court target holds for b,σ,K, and let
  P⊂H(b,σ)
be its compact perfect subset. For each x∈P, let c(x) be the unique
admissible code and form J_x.

The Royal Court theorem gives algebraic independence over K of
  {F_(χ,k)(x): x∈P, (χ,k)∈I}.

By §2 this family is exactly
  { [J_x^(k-1)(0)]_(χ,0}/(k-1)! :
       x∈P, χ primitive, k≥1 }.

Multiplication by the nonzero rational integer (k-1)! does not change
algebraic independence over K. Therefore, conditional on Royal Court,
the collection of all indicated matrix-resolvent Taylor-jet entries is
algebraically independent over K.

Equivalently, every nonzero polynomial over K in finitely many distinct
entries selected from
  (x,χ,k) ↦ [J_x^(k-1)(0)]_(χ,0}
has nonzero value.

This is a genuine spectral reformulation of the Royal Court conclusion:
the independent generators are Taylor coefficients of positive
matrix-Herglotz resolvent germs.

## 4. What this does not prove

The base field matters.

Royal Court assumes K is countable. The result is algebraic independence
of complex Taylor coefficients over that fixed K.

It does NOT imply differential-algebraic independence of the analytic
germs over ℂ(w). Every Taylor coefficient is itself an element of ℂ, so
coefficient algebraic independence over K cannot be used as a
differential-algebraic-independence argument over ℂ(w).

It also does not by itself prove:
- differential transcendence of any one J_x;
- differential algebraic independence of distinct J_x;
- FDSP₂ hypertranscendence;
- algebraic independence of the full resolvent functions as elements
  of a differential field over ℂ(w);
- any P-admission or OZDI consequence.

A separate theorem would be needed to convert the K-algebraic
independence of the jet-value family into a differential-algebraic
statement over a specified smaller differential base field. Such a
conversion must account for the coefficients of a proposed
differential polynomial and cannot silently replace K by ℂ.

## 5. Relation to FDSP₂

The exact Royal Court/FDSP₂ coordinate identity means the resolvent jet
entries are also the FDSP₂ deformed Dirichlet coordinates. Thus the
Royal Court theorem supplies algebraically independent special-value
jets of the code-dependent HVR resolvent family.

This does not transfer positive-parameter FDSP₂ germ hypertranscendence
to the boundary or to the HVR resolvent without an additional
specialization theorem.

A possible next endpoint is a finite-order specialization map:
  FDSP₂ mixed derivative block
    -> Royal Court Dirichlet coordinate block
    -> HVR resolvent Taylor-jet block,
with exact factorial, shift and character normalization.

## 6. Evidence register

Exact identities:
  - matrix measure positivity;
  - matrix Herglotz transform Laurent expansion;
  - analytic germ J_c(w) and its Taylor derivatives;
  - Royal Court coordinate = principal-column HVR moment;
  - Royal Court coordinate = FDSP₂ deformed Dirichlet coordinate.

Conditional consequence:
  - joint algebraic independence over K of the HVR resolvent Taylor-jet
    entries, conditional on the frozen Royal Court target.

Not established:
  - native verification of Royal Court CS01–CS07;
  - differential algebraic independence over ℂ(w);
  - FDSP₂ hypertranscendence transfer;
  - equality with the separate continuous SOLOBOLO measure;
  - equality with the Mangoldt-weighted FDSP₂ Gram pencil.

No Lean compilation, worker submission, or kernel verification is claimed.
