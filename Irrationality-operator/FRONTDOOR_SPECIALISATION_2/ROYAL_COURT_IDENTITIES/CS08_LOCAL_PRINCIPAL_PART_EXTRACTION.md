# CS08_LOCAL_PRINCIPAL_PART_EXTRACTION

**Parent:** CS08_POLE_SEPARATION_TAIL_RANK
**Purpose:** replace global meromorphic-continuation reasoning with a local coefficient-extraction lemma.
**Status:** exact on-paper derivation; Lean formalization pending.
**Signal:** ! useful formalization reduction.

## 1. Setup

For a fixed enhanced label (χ,k,m,q), put
  a_n=χ(n)(-log n)^m n^(-(2k+3)),
  H(z)=Σ_(n≥1) a_n/(1-z/n²),
  G_q(z)=P_q(θ)H(z),
  θ=z d/dz,
  P_q(X)=∏_(r=0)^(q-1)(X+1-r).

For any fixed N≥1, choose a disc
  D_N={z:|z-N²|<δ_N}
with δ_N>0 small enough that it contains no other square n².

Split
  H(z)=a_N/(1-z/N²)+H_N^reg(z),
where
  H_N^reg(z)=Σ_(n≠N) a_n/(1-z/n²).

The series defining H_N^reg converges normally on a sufficiently small
closed disc around N²: finitely many nearby denominators are bounded
away from zero, and for large n the denominator is uniformly bounded
below by (say) 1/2 while Σ|a_n|<∞. Hence H_N^reg is holomorphic near N².

Differential operators preserve holomorphy, so
  P_q(θ)H_N^reg
is holomorphic near N².

## 2. Exact leading singular coefficient

Use
  u=1-z/N², so z=N²(1-u), θ=-(1-u)d/du.

For r≥1,
  θ(u^-r)=r u^(-r-1)-r u^-r.

Inductively,
  θ^q(u^-1)=q!u^(-q-1)+Σ_(r=1)^q b_(q,r)u^-r
for explicit integers b_(q,r).

Since P_q is monic of degree q,
  P_q(θ)(u^-1)=q!u^(-q-1)+O(u^-q).

Therefore
  G_q(z)=a_N q!u^(-q-1)+O(u^-q)
plus a holomorphic function.

Equivalently, the local extraction identity is
  lim_(z→N²) (1-z/N²)^(q+1) G_q(z)=q!a_N.

This limit is the only principal-part information required by CS08.

## 3. Finite sums and largest-q extraction

For a finite enhanced-label set I and coefficients α_i, define
  G(z)=Σ_(i∈I) α_i G_(i)(z).

Let Q=max_i q_i. At z=N²,
  lim_(z→N²) (1-z/N²)^(Q+1)G(z)
   =Q! Σ_(i:q_i=Q) α_i
       χ_i(N)(-log N)^(m_i)N^(-(2k_i+3)).

If the coefficient sequence relation vanishes for all j≥L, then
  G(z)=Σ_(j=0)^(L-1) r_j z^j
on |z|<1. The right side is a polynomial. By analytic continuation
of the locally normally convergent resolvent series, G equals that
polynomial on the connected complement of the square poles. Hence
the displayed local limit is zero.

Thus for every N≥1,
  Σ_(i:q_i=Q) α_i χ_i(N)(-log N)^(m_i)N^(-(2k_i+3))=0.

Restrict N to primes and invoke the ordinary FDSP2 prime-row theorem.
This forces α_i=0 for every i with q_i=Q. Descend over q.

## 4. Alternative: avoid a named meromorphic-function API

A Lean development need not package the whole expression as a global
meromorphic function if the available library interface is awkward.

It is enough to formalize:
1. normal convergence of H_N^reg on a small disc;
2. continuity/holomorphy of its finite derivatives there;
3. the explicit derivative formula for the singular summand;
4. the scaled limit at u→0;
5. the identity theorem from the unit-disc power series to the
   punctured connected domain (or a local analytic-continuation lemma).

A useful API boundary is:
  hasDerivAt_resolvent_term
  hasSum_resolvent_regular_part
  scaled_principal_part_limit
  finite_sum_principal_part_limit.

The global meromorphic object is conceptually convenient but not
logically necessary if the proof uses overlapping discs and analytic
continuation of the locally uniform series.

## 5. Evidence boundary

This is a local refinement of CS08 pole separation, not a new
mathematical assumption. The local limit formula and the largest-q
coefficient extraction are derived exactly on paper.

Still required:
- Lean proof of normal convergence of the regular-part series;
- Lean proof of the local singular expansion;
- analytic-continuation identity linking the unit-disc power series
  to the resolvent near each square pole;
- invocation of the ordinary prime-row donor.

No RH, QQRH, PNT, or zero-location premise is used.
No Lean compilation, worker submission, or kernel verification is claimed.
