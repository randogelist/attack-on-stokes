# CS08_S_DERIVATIVE_MOMENT_DETERMINANT

**Target:** explicit first-entry coefficient certificates including the s-derivative order m.
**Scope:** trivial primitive character, fixed k=1, fixed deformation order q, s-orders m=0,...,d-1.
**Status:** exact positive determinant identity on paper; Lean formalization pending.
**Role:** concrete finite witness complementary to the general FDSP2 prime-row argument.

## 1. Coefficient matrix

For the trivial character and k=1,
  C_(m,q)(j)=(j+1)_(q) ζ^(m)(5+2j).

Fix d≥1 and choose a tail start j≥max(L,q-1). Use the d consecutive digit columns
  j,j+1,...,j+d-1
and the d s-derivative rows
  m=0,1,...,d-1,
with q fixed.

The determinant is
  det M_(d,j,q)
   = [∏_(r=0)^(d-1)(j+r+1)_(q)]
       det[ζ^(m)(5+2(j+r))]_(m,r=0)^(d-1).

All falling-factorial factors are strictly positive under j≥q-1.

## 2. Moment representation

For real s>1,
  ζ^(m)(s)=Σ_(n≥1)(-log n)^m n^(-s).

Put x_n=-log n and y_n=n^(-2). Then
  ζ^(m)(5+2(j+r))
   =Σ_(n≥1) n^(-5-2j) x_n^m y_n^r.

The d×d derivative matrix is therefore a product of two infinite
rectangular matrices:
  A_(m,n)=x_n^m,
  B_(n,r)=n^(-5-2j)y_n^r.

Applying finite Cauchy-Binet to truncations and passing to the limit
using absolute convergence gives
  D_(d,j):=det[ζ^(m)(5+2(j+r))]
   =Σ_(1≤n₁<...<n_d)
      (∏_(a=1)^d n_a^(-5-2j))
      det[x_(n_a)^m]_(m,a)
      det[y_(n_a)^r]_(a,r).

The two determinants are Vandermonde determinants:
  det[x_(n_a)^m]_(m,a)
    =∏_(a<b)(x_(n_b)-x_(n_a)),
  det[y_(n_a)^r]_(a,r)
    =∏_(a<b)(y_(n_b)-y_(n_a)).

Since n₁<...<n_d, both x_n=-log n and y_n=n^-2 are strictly
decreasing. Each Vandermonde has sign (-1)^(d(d-1)/2), so their
product is strictly positive.

Every summand is positive, and at least one summand exists (for
example n_a=a). Therefore
  D_(d,j)>0.

Consequently
  det M_(d,j,q)>0.

This is an exact positive determinant for every d, every fixed q,
and every sufficiently late consecutive block.

## 3. Gram certificate

Normalize the digit columns by
  δ_r=denom(b,j+r+1)>0.

The normalized coefficient matrix is
  N_(d,j,q)=M_(d,j,q) diag(δ_0^-1,...,δ_(d-1)^-1).

Its row Gram matrix G=N N* is positive definite, and
  det G
   = |det M_(d,j,q)|² / ∏_(r=0)^(d-1)δ_r²
   >0.

The Cauchy-Binet expansion above gives a positive sum-of-squares/
positive-moment representation for this Gram determinant. This is a
genuine finite GP/HVR-style Gram certificate for the mixed family
with varying s-derivative order and fixed t-derivative order.

## 4. What is covered

This establishes explicit invertible consecutive digit blocks for
  {(χ₀,k=1,m,q): 0≤m<d}
for every fixed q, including q=0.

It therefore adds the s-derivative order to the earlier q-Vandermonde
certificate.

It does not yet establish a single determinant with both m and q
varying independently in one rectangular family, nor does it cover
multiple characters or k-values. Those remain covered by the general
tail-rank route conditional on FDSP2 prime-row independence.

## 5. Formalization route

1. Prove the finite Cauchy-Binet determinant expansion for truncated
   Dirichlet sums.
2. Establish absolute convergence of the determinant expansion using
   the log-moment bounds at real part at least 5.
3. Prove the two Vandermonde sign identities for the strictly
   decreasing sequences -log n and n^-2.
4. Pass to the infinite limit and use the positive term indexed by
   n_a=a to obtain strict positivity.
5. Multiply by the positive falling-factorial column factors and
   FRONTDOOR denominator normalization.

No RH, QQRH, PNT, or zero-location input is used.

No Lean compilation, worker submission, or kernel verification is claimed.
