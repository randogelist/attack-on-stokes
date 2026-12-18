# CS08_ANALYTICAL_FINAL_CONDITIONAL_CLOSURE

**Target:** CS08_FULL_CARRIER_PERFECT_INDEPENDENCE
**Scope:** fixed b≥2, 0≤σ≤1, countable subfield K⊂ℂ.
**Status:** analytical proof route closed on paper, conditional on the exact FDSP2 prime-row theorem and FRONTDOOR source definitions. Not Lean-verified.
**Not claimed:** arbitrary analytic-subset version, differential-algebraic independence, P-admission, OZDI.

## 1. Final endpoint

There should exist a compact perfect set P⊂H(b,σ), |P|=continuum, such that
  {V_(χ,k,m,q)(x): x∈P, χ primitive, k≥1, m,q≥0}
is algebraically independent over K.

Here x is transported through the unique code c(x), and
  V_(χ,k,m,q)(c)
   = [∂_s^m∂_t^q
       transform(characterTwist χ,A_c,s+2k+1,t)]_(s=0,t=1),
  A_c(z)=1+Σ_(j≥0)c(j)/denom(b,j+1) z^(j+1).

## 2. Exact coefficient formula

Termwise differentiation in the absolutely convergent half-plane gives
  V_i(c)=B_i+Σ_(j≥0)c(j) C_i(j)/denom(b,j+1),
where
  B_i = if q=0 then L^(m)(2k+1,χ) else 0,
  C_i(j)=(j+1)_(q)L^(m)(2k+2j+3,χ).

The t-derivative contributes
  (j+1)_(q) n^(-2j-2),
because the chain factor n^(-2q) cancels the n^(2q) from evaluating the qth derivative of z^(j+1) at z=n^-2. Thus the Dirichlet exponent is independent of q.

## 3. Tail rank theorem

For every finite set I of distinct enhanced labels and every L,
  {j↦C_i(j): i∈I}
is linearly independent on j≥L.

Proof:
- A finite relation expands into Σ_n n^(-2j)P_n(j)=0.
- P_n(X)=Σ_q A_(n,q)(X+1)_(q), with degree bounded by Q=max q.
- A uniform summable majorant is C(j+1)^Q b_n, where
  b_n=n^-5(1+log n)^M and M=max m.
- If n₀ is the least index with P_n₀≠0, multiplication by n₀^(2j) bounds |P_n₀(j)| by
  C'(j+1)^Q(n₀/(n₀+1))^(2(j-L)),
  which tends to zero.
- A nonzero polynomial cannot tend to zero along an integer tail, so every P_n is identically zero.
- Distinct degrees of (X+1)_(q) force A_(n,q)=0.
- Restriction to primes and the injective map
  (χ,k,m)↦Ordinary(χ,2k+3,m)
  invoke the ordinary-row restriction of FDSP2 prime_rows_independent.

Therefore every tail of the coefficient columns spans the full finite output space. In particular, arbitrarily late invertible digit blocks exist.

## 4. Continuity

For fixed m,
  |L^(m)(2k+2j+3,χ)|≤M_m:=Σ_(n≥1)(log n)^m n^-5<∞.
Also (j+1)_(q)≤(j+1)^q and
  c(j)/denom(b,j+1)≤1/denom(b,j).
Hence the enhanced digit terms are uniformly bounded by
  M_m (j+1)^q/denom(b,j),
a summable sequence because denom grows super-exponentially.
The M-test gives uniform convergence over all admissible codes and continuity of every V_i. The code/readout homeomorphism transfers continuity to H(b,σ).

## 5. Binary unisolvence

Let E be a complex vector space of finite dimension d. At each of D stages choose a basis v_(r,1),...,v_(r,d) of E from fresh late digit columns. Let
  S₀={0},
  S_(r+1)=S_r ∪ ⋃_(j=1)^d(S_r+v_(r,j)).

Every point in S_D is realized by binary choices 1 or 2 at the selected Dd digit positions.

Induction proves S_D is unisolvent for polynomials of total degree ≤D:
if P vanishes on S_(r+1), then every Δ_(v_(r,j))P vanishes on S_r. By induction each finite difference is identically zero. Hence P is invariant under translation by a basis of E, so P is constant; since P(0)=0, P=0.

For n parameter blocks and finite label set J, take E=(ℂ^J)^n. Tail rank supplies the basis independently in each block. Thus every nonzero finite-block polynomial relation has empty interior in the full code product. Continuity makes its zero set closed.

This works for all σ∈[0,1]; it only uses that each digit has at least two admissible values.

## 6. Full-carrier fusion

The enhanced index I_CS08=DirichletLIndex×ℕ×ℕ is countable. For countable K, all finite-arity nonzero polynomial relations are countable.

Their closed nowhere-dense zero sets on finite products of the full compact perfect carrier H(b,σ) can be enumerated. The existing generic CS04 cs04_countable_fusion gives a continuous injection from Cantor space into H avoiding every scheduled relation on tuples of distinct branches. Its range is a compact perfect set P of cardinality continuum.

Finite support of multivariate polynomials and variable renaming then convert relation avoidance into algebraic independence of the full family on P×I_CS08.

This uses the generic fusion core on the full carrier. It does not invoke the stronger wrapper that requires nowhere-density on every arbitrary perfect subcarrier.

## 7. Exact remaining proof obligations

There is no further analytical conjecture identified for this full-carrier endpoint. The remaining work is formalization/evidence:

1. Generic exponential-polynomial Dirichlet uniqueness.
2. Falling-factorial coefficient extraction.
3. Ordinary-row donor adapter and exact source-receipt reconciliation.
4. Uniform continuity/M-test in Lean.
5. Binary finite-difference unisolvence in finite-dimensional complex space.
6. Multiblock relation continuity and empty-interior provider.
7. Countable polynomial scheduler and generic CS04 fusion adapter.
8. Native E-worker compilation and kernel-check evidence.

The existing prime_rows_independent theorem's proof uses prime residue class 1 to remove the fixed twist, separates the jet rows by mode collection, and then separates primitive ordinary characters on unit groups. CS08 only restricts its conclusion to the ordinary summand after q-block separation.

## 8. Scope boundary

The theorem above is for the full carrier H(b,σ). It does not imply the same result inside every uncountable analytic subset S⊂H(b,σ). That stronger quantifier requires relative nondegeneracy or countable polynomial fibers.

It also does not imply differential-algebraic independence over ℂ(s): algebraic independence of numerical mixed-jet specializations over K is a different statement.

No Lean compilation, worker submission, or kernel verification is claimed.
