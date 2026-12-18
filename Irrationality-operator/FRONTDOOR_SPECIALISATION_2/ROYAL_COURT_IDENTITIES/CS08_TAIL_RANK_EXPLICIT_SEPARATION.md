# CS08_TAIL_RANK_EXPLICIT_SEPARATION

**Parent:** CS08_FDSP2_DERIVATIVE_ENHANCED_FIBERS
**Purpose:** sharpen and audit the finite coefficient-row nondegeneracy proof.
**Status:** complete on paper, assuming the pinned FDSP2 prime-row theorem; Lean formalization pending.

## 1. Coefficient family

For a finite set of distinct labels
  I⊂{(χ,k,m,q): χ primitive, k≥1, m,q≥0},
put
  C_(χ,k,m,q)(ℓ)
   =(ℓ+1)_(q) L^(m)(2k+2ℓ+3,χ).

Suppose a finite relation holds on a tail:
  Σ_(i∈I) α_i C_i(ℓ)=0 for every integer ℓ≥L.

For Re(s)>1,
  L^(m)(s,χ)=Σ_(n≥1)χ(n)(-log n)^m n^(-s).
Hence the relation is
  Σ_(n≥1)n^(-2ℓ)P_n(ℓ)=0,
where
  P_n(X)=Σ_(q=0)^Q (X+1)_(q) A_(n,q),
  A_(n,q)=Σ_(i∈I,q_i=q)
      α_i χ_i(n)(-log n)^(m_i)n^(-2k_i-3),
and Q=max_i q_i.

The interchange is justified by absolute convergence, uniformly for
integer ℓ≥L, because every Dirichlet exponent is at least 5 and the
relation has finite support.

## 2. Uniform polynomial coefficient bound

For all integers ℓ≥0,
  |(ℓ+1)_(q)|≤(ℓ+1)^q≤(ℓ+1)^Q.
Also |χ_i(n)|≤1. Since k_i≥1,
  |A_(n,q)|
   ≤Σ_(i:q_i=q)|α_i| n^(-5)(log n)^(m_i).

Therefore there is a constant C_I>0, depending only on the finite
relation, such that
  |P_n(ℓ)|
   ≤C_I(ℓ+1)^Q n^(-5)(1+log n)^M,
where M=max_i m_i. The sequence
  n↦n^(-5)(1+log n)^M
is summable.

## 3. Least-index exponential separation

Assume some P_n is nonzero and choose the least n₀≥1 with
P_(n₀)≠0. Multiplying the relation by n₀^(2ℓ) gives
  P_(n₀)(ℓ)
   =-Σ_(n>n₀)(n₀/n)^(2ℓ)P_n(ℓ).

For every n>n₀,
  (n₀/n)^(2ℓ)≤(n₀/(n₀+1))^(2ℓ).
Consequently
  |P_(n₀)(ℓ)|
   ≤C_I(ℓ+1)^Q
      (n₀/(n₀+1))^(2ℓ)
      Σ_(n>n₀)n^(-5)(1+log n)^M.

The final sum is finite and the exponential factor dominates the
polynomial factor. Thus P_(n₀)(ℓ)→0 as ℓ→∞ along the integer tail.
A nonzero complex polynomial cannot tend to zero along the positive
integers. Contradiction.

Hence
  P_n≡0 as a polynomial for every n≥1.

This gives an explicit exponential remainder bound; no unquantified
"dominant term" argument is needed.

## 4. Separate the derivative orders

For fixed n, the identity P_n≡0 reads
  Σ_(q=0)^Q A_(n,q)(X+1)_(q)=0.

The polynomials (X+1)_(q) have distinct degrees q and leading
coefficient 1, so they are linearly independent. Therefore
  A_(n,q)=0 for every n and q.

Fix q. Then
  Σ_(i:q_i=q) α_i χ_i(n)(-log n)^(m_i)n^(-2k_i-3)=0
for every n≥1, hence in particular for every prime n.

The corresponding FDSP2 ordinary row labels are
  Ordinary(χ_i,h_i=2k_i+3,m_i).
For fixed q, distinct enhanced labels give distinct ordinary labels.
The existing theorem prime_rows_independent therefore implies
  α_i=0 for every i with q_i=q.

As q was arbitrary, every α_i=0.

## 5. Tail spanning and determinant witness

We have proved that for every finite I and every L,
  {C_i|_(ℓ≥L):i∈I}
is linearly independent as a family of scalar sequences.

Equivalently, the vectors
  C(ℓ)=(C_i(ℓ))_(i∈I), ℓ≥L,
span ℂ^|I|. Otherwise a nonzero linear functional α would annihilate
every such column, contradicting the result above.

Thus one can choose distinct ℓ₁,...,ℓ_d≥L such that
  det(C_i(ℓ_j))_(i,j)≠0.

Multiplying column j by the nonzero scalar
  1/denom(b,ℓ_j+1)
preserves nonvanishing of the determinant. This is precisely the
invertible finite digit block needed by the CS08 binary-unisolvence
argument.

## 6. Evidence boundary

This closes the on-paper analytical finite coefficient nondegeneracy
obligation, conditional only on the exact source theorem
prime_rows_independent and its hypotheses.

The result does not require RH, QQRH, PNT, or any zero-location
assumption. It is an absolute-convergence and prime-row separation
argument in Re(s)>1.

Remaining work:
- encode the polynomial-valued Dirichlet expansion and exponential
  tail estimate in Lean;
- formalize the falling-factorial basis separation;
- instantiate the exact FDSP2 Ordinary labels and invoke the parent
  prime-row theorem;
- formalize the binary finite-difference and multiblock fusion adapters.

No Lean compilation, worker submission, or kernel verification is claimed.
