# CS08_ANALYTIC_BOTTLENECK_CLOSURE_AUDIT

**Target:** CS08_FULL_CARRIER_PERFECT_INDEPENDENCE
**Status:** analytical provider reduced to explicit finite lemmas; all on-paper proof obligations are discharged conditionally on the pinned FDSP2 prime-row theorem and FRONTDOOR carrier topology.
**Evidence:** not Lean-verified; this audit does not promote the parent theorem or CS08 source.

## 1. Exact enhanced coordinate

For admissible code c, write
  A_c(z)=1+Σ_(j≥0) a_j z^(j+1),
  a_j=c(j)/denom(b,j+1).

For i=(χ,k,m,q), define
  V_i(c)=
    [∂_s^m∂_t^q
      Σ_(n≥1) χ(n)A_c(t/n²)n^(-s-2k-1)]_(s=0,t=1).

Termwise differentiation gives
  V_i(c)=B_i+Σ_(j≥0)a_j C_i(j),
where
  B_i=1_(q=0)L^(m)(2k+1,χ),
  C_i(j)=(j+1)_(q)L^(m)(2k+2j+3,χ).

The t-derivative normalization is exact:
  (d^q/dt^q)[(t/n²)^(j+1)]_(t=1) / n^(2q)
    =(j+1)_(q)n^(-2(j+1)).
Thus the Dirichlet exponent is 2k+2j+3, independent of q. This is
why q appears only as a falling-factorial polynomial in j.

## 2. Uniform continuity bound

For k≥1, j≥0, primitive χ and fixed m,
  |L^(m)(2k+2j+3,χ)|
   ≤ Σ_(n≥1)(log n)^m n^(-5)=:M_m<∞.

Since 0≤(j+1)_(q)≤(j+1)^q and
  0≤a_j≤1/denom(b,j),
we have
  |a_j C_i(j)|≤M_m (j+1)^q/denom(b,j).

The denominator grows at least as 2^(3^(j+1)) for b≥2.
Consequently the majorant is summable. The Weierstrass M-test gives
uniform convergence over all admissible codes, hence continuity of
each enhanced coordinate in the product topology. Transport by the
FRONTDOOR code/readout homeomorphism gives continuity on H(b,σ).

This estimate is independent of σ and includes σ=0 and σ=1.

## 3. Tail coefficient rank

Fix a finite set I of distinct enhanced labels. Suppose
  Σ_(i∈I) α_i C_i(j)=0 for all j≥L.

Expand
  L^(m)(2k+2j+3,χ)
   =Σ_(n≥1)χ(n)(-log n)^m n^(-2k-2j-3).

Then
  Σ_(n≥1)n^(-2j)P_n(j)=0,
where
  P_n(X)=Σ_q (X+1)_(q) A_(n,q),
  A_(n,q)=Σ_(i:q_i=q)
     α_i χ_i(n)(-log n)^(m_i)n^(-2k_i-3).

Let Q=max q_i and M=max m_i. There is C_I such that
  |P_n(j)|≤C_I(j+1)^Q n^(-5)(1+log n)^M.
The n-majorant is summable.

If P_n is nonzero for some n, let n₀ be the least such index.
Multiplying the relation by n₀^(2j) yields
  |P_(n₀)(j)|
   ≤C_I(j+1)^Q
      (n₀/(n₀+1))^(2(j-L))
      Σ_(n>n₀)n^(-5)(1+log n)^M.
The right side tends to zero exponentially. A nonzero polynomial
cannot tend to zero along all sufficiently large integers. Thus
P_n=0 for every n.

The polynomials (X+1)_(q) have distinct degrees and leading
coefficient one. Hence A_(n,q)=0 for every n,q.

Fix q and restrict n to primes p:
  Σ_(i:q_i=q) α_i χ_i(p)(-log p)^(m_i)p^(-(2k_i+3))=0.

These are exactly the FDSP2 ordinary prime rows with labels
  Ordinary(χ_i, h_i=2k_i+3, m_i=m_i).
The ordinary-row restriction of `prime_rows_independent`
forces all α_i=0. Therefore every tail of the coefficient-column
family spans the full finite output space. Arbitrarily late invertible
digit blocks exist.

No RH, QQRH, PNT, or zero-location premise is used.

## 4. Binary finite-difference unisolvence

Let E be a complex vector space of finite dimension d. At each stage
r choose a basis v_(r,1),...,v_(r,d) of E from fresh digit columns.
Set S₀={0} and
  S_(r+1)=S_r ∪ ⋃_(j=1)^d(S_r+v_(r,j)).

Every point of S_r is realized by binary digit changes (each chosen
digit is either 1 or 2).

Inductively, S_r is unisolvent for polynomials of total degree ≤r.
If P vanishes on S_(r+1), then for every stage basis vector v,
  Δ_vP(x)=P(x+v)-P(x)
vanishes on S_r. Its degree is at most r, so Δ_vP=0 identically.
Thus P is invariant under translation by every vector of a basis.
After a linear coordinate change, P is periodic with period one in
each coordinate. A complex polynomial with a nonzero period in one
variable is constant in that variable. Hence P is constant; P(0)=0
forces P=0.

For a polynomial of degree D, D stages and Dd binary digit positions
suffice. Degree zero is immediate.

## 5. Full finite-product nowhere-density

For n parameter blocks and a finite enhanced label set J, the output
space is E=(ℂ^J)^n. In each parameter block, tail rank supplies
|J| fresh digit columns forming a basis of ℂ^J. Across blocks these
form a basis of E.

On any product cylinder in the full code carrier, freeze all
unselected digits and vary the selected digits between 1 and 2.
The attainable readout increments contain the unisolvent set S_D,
where D is the degree of the proposed nonzero polynomial relation.
Therefore the polynomial cannot vanish on the entire cylinder.

Coordinate continuity makes each relation zero set closed. The
binary argument makes its interior empty. Thus every finite-arity
polynomial relation is a closed nowhere-dense subset of the full
carrier product H(b,σ)^n.

This statement is only for the full carrier and its finite products.
It does not imply relative nowhere-density on every arbitrary perfect
subset of H(b,σ).

## 6. Generic fusion consequence

The enhanced index
  CS08Index=DirichletLIndex×ℕ×ℕ
is countable. For countable K, the collection of all finite-arity
nonzero MvPolynomial relations over K in these coordinates is
countable.

Enumerate the corresponding closed nowhere-dense relations on
H(b,σ)^n. The existing generic CS04 countable-fusion engine applies
to the full compact perfect carrier H(b,σ), provided its carrier
hypotheses and the relation adapter are formalized.

It yields a Cantor embedding into H(b,σ) avoiding every scheduled
relation on tuples of distinct branches. Finite-support polynomial
renaming then gives algebraic independence of the full family
indexed by P×CS08Index.

## 7. Exact remaining conditions

There is no unidentified analytical conjecture remaining for the
full-carrier CS08 statement. The remaining proof obligations are:

A. Formalize the generic exponential-polynomial uniqueness estimate.
B. Formalize the FDSP2 ordinary-row restriction and reconcile its
   exact source pin with the historical worker receipt.
C. Formalize the finite-difference unisolvence induction.
D. Formalize continuity from the explicit summable majorant.
E. Formalize the full-product relation adapter and countable scheduler.
F. Apply the existing CS04 generic fusion and finite-support recovery.

The stronger theorem for every uncountable analytic subset S⊂H(b,σ)
still requires a relative nondegeneracy or countable-fiber theorem.
Ambient nowhere-density does not suffice.

No differential-algebraic independence over ℂ(s), no P-admission,
and no OZDI consequence is asserted.

No Lean compilation, worker submission, or kernel verification is claimed.
