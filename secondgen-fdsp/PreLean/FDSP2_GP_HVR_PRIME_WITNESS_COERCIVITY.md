# FDSP2_GP_HVR_GRAM_PENCIL — prime-witness coercivity

**Endpoint:** `FDSP2_GP_HVR_PRIME_WITNESS_COERCIVITY`
**Status:** complete on-paper finite-dimensional derivation; Lean source/formalization pending.
**Scope:** fixed finite coordinate block only.

## 1. Prime witness

Fix a finite set
  I = {(k_j,m_j) : 1≤j≤d}
of distinct pairs and define
  φ_j(n)=n^(-2k_j)(-log n)^(m_j).

The prime-row separation lemma implies that the row vectors
  v(p)=(φ_1(p),...,φ_d(p))
span ℝ^d as p ranges over primes. Hence choose distinct primes
  p_1,...,p_d
such that the square matrix
  R[a,j]=φ_j(p_a)
is invertible.

Put
  N₀=max_a p_a.
With the repository's support convention n<N and support integer n+1,
all selected primes occur in every truncation N≥N₀.

## 2. Explicit positive lower matrices

Let
  W_G=diag(p_a^(-3)),
  W_H=diag(Λ(p_a)p_a^(-3))
     =diag((log p_a)p_a^(-3)).

Both diagonal matrices are positive definite. The finite Gram matrices
are sums of positive semidefinite rank-one matrices:
  G_(I,N)=Σ_(n<N) (n+1)^(-3) v(n+1)^T v(n+1),
  H_(I,N)=Σ_(n<N) Λ(n+1)(n+1)^(-3) v(n+1)^T v(n+1).

The selected-prime terms are a sub-sum, so for every N≥N₀,
  G_(I,N) ⪰ Rᵀ W_G R,
  H_(I,N) ⪰ Rᵀ W_H R.

Since R is invertible,
  C_G=RᵀW_GR ≻ 0,
  C_H=RᵀW_HR ≻ 0.

Define
  c_G=λ_min(C_G)>0,
  c_H=λ_min(C_H)>0.

Then
  G_(I,N) ⪰ c_G Id,
  H_(I,N) ⪰ c_H Id
for every N≥N₀. This is uniform in the truncation N for the fixed block I.

## 3. Uniform spectral confinement for the fixed block

The infinite Gram sums converge entrywise. Write their limiting matrices
  G_(I,∞), H_(I,∞).

They are positive definite and dominate every finite truncation:
  G_(I,N) ⪯ G_(I,∞),
  H_(I,N) ⪯ H_(I,∞).

For positive semidefinite finite matrices, operator norm is bounded by
the trace. Therefore
  ‖G_(I,N)‖ ≤ tr(G_(I,∞)),
  ‖H_(I,N)‖ ≤ tr(H_(I,∞)).

For any nonzero vector x, the generalized Rayleigh quotient satisfies
  xᵀH_(I,N)x / xᵀG_(I,N)x
    ≥ c_H / tr(G_(I,∞)),
and
  xᵀH_(I,N)x / xᵀG_(I,N)x
    ≤ tr(H_(I,∞)) / c_G.

Thus every generalized eigenvalue λ of
  H_(I,N)x = λ G_(I,N)x
obeys the explicit fixed-block interval
  c_H/tr(G_(I,∞))
    ≤ λ ≤
  tr(H_(I,∞))/c_G
for all N≥N₀.

Both endpoints are finite and strictly positive.

This is stronger than merely proving that the finite pencil has positive
real roots: it prevents spectral escape to zero or infinity as the
truncation grows, with I held fixed.

## 4. Scope limits

The constants c_G and c_H depend on the selected prime witness and hence
on I. No uniformity as I grows is claimed.

This does not prove:
- interlacing as coordinates are added;
- convergence of empirical eigenvalue distributions as |I| grows;
- a common bound independent of I;
- equality with the AHVRPNT zero-side Gram;
- numerical algebraic independence or P-admission.

## 5. Formalization tasks

1. Package the selected-prime evaluation matrix as an invertible linear map.
2. Prove the selected-prime rank-one sums are lower bounds in the
   Loewner order.
3. Extract positive lower eigenvalue bounds for the two witness matrices.
4. Prove finite truncation monotonicity in the Loewner order.
5. Apply the generalized Rayleigh quotient bounds.
6. Retain all constants as explicit finite-block data.

No Lean compilation, worker submission, or kernel verification is claimed.
