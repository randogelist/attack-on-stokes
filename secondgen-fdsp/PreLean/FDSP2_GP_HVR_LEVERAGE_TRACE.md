# FDSP2_GP_HVR_LEVERAGE_TRACE

**Parent:** FDSP2_GP_HVR_GRAM_PENCIL
**Target:** first-moment control of the generalized spectral family
**Status:** exact finite-dimensional identities derived; dimension-uniform bound remains WX.
**Scope:** fixed finite coordinate block first; then coordinate dimension growth.

## 1. Feature operator

Fix finite I with d=|I| and let
  φ_i(n)=n^(-2k_i)(-log n)^(m_i),
  w_n=n^(-3).

For a truncation N, define A_N:ℝ^I→ℝ^{\{1,...,N\}} by
  (A_N x)_n = sqrt(w_n) ⟨v_n,x⟩,
where v_n=(φ_i(n))_(i∈I).

Then
  G_(I,N)=A_NᵀA_N,
  H_(I,N)=A_NᵀD_N A_N,
where D_N=diag(Λ(n)).

Assume G_(I,N) is positive definite. Define
  P_N=A_N G_(I,N)^(-1) A_Nᵀ.

Then P_N is symmetric and idempotent:
  P_Nᵀ=P_N,
  P_N²=P_N.
It is the orthogonal projection onto range(A_N), so
  0⪯P_N⪯Id,
  tr(P_N)=rank(P_N)=d.

## 2. Leverage scores

Define
  ℓ_(I,N)(n)=(P_N)_(n,n)
            =w_n v_nᵀG_(I,N)^(-1)v_n.

Projection positivity gives
  0≤ℓ_(I,N)(n)≤1,
and the trace identity gives
  Σ_(n≤N) ℓ_(I,N)(n)=d.

Thus the normalized leverage scores form a probability distribution
on {1,...,N}:
  π_(I,N)(n)=ℓ_(I,N)(n)/d.

## 3. Exact spectral first-moment identity

Cyclicity of trace gives
  tr(G_(I,N)^(-1)H_(I,N))
    =tr(A_N G_(I,N)^(-1) A_Nᵀ D_N)
    =tr(P_N D_N)
    =Σ_(n≤N) Λ(n)ℓ_(I,N)(n).

If λ₁,...,λ_d are the generalized eigenvalues of (H_(I,N),G_(I,N)),
then
  (1/d)Σ_j λ_j
    =Σ_(n≤N) Λ(n)π_(I,N)(n).

Hence the empirical spectral first moment is exactly the expectation
of the von-Mangoldt function under the normalized leverage distribution.

Since Λ(n)≤log n,
  (1/d)tr(G^(-1)H)
    ≤Σ_n (log n)π_(I,N)(n)
    ≤log N.

This is a finite-N bound; it is not uniform as N→∞.

## 4. Infinite truncation limit for fixed I

For fixed finite I, the GP and HVR Gram entries converge absolutely.
Let
  G_I=Σ_n w_n v_nv_nᵀ,
  H_I=Σ_n w_nΛ(n)v_nv_nᵀ.

The prime-witness argument gives G_I≻0 and H_I≻0.
Entrywise convergence in fixed dimension implies
  G_(I,N)→G_I,
  H_(I,N)→H_I,
and therefore
  tr(G_(I,N)^(-1)H_(I,N))
    →tr(G_I^(-1)H_I).

Define the infinite-block leverage score
  ℓ_I(n)=w_n v_nᵀG_I^(-1)v_n.

The feature operator A:ℝ^I→ℓ² is Hilbert-Schmidt because
  tr(G_I)=Σ_n w_n‖v_n‖²<∞.
The operator
  P=A G_I^(-1)A*
is the rank-d orthogonal projection onto range(A). Consequently
  0≤ℓ_I(n)=P_(n,n)≤1,
  Σ_n ℓ_I(n)=d.

The trace identity passes to the limit:
  tr(G_I^(-1)H_I)=Σ_n Λ(n)ℓ_I(n).

Thus for fixed I the limiting empirical spectral measure exists and
has finite first moment.

## 5. Dimension-growth criterion

Choose a canonical nested exhaustion I_d of ℕ₀² and let
  μ_d=(1/d)Σ_(j=1)^d δ_(λ_j(I_d)),
where λ_j(I_d) are the generalized eigenvalues of the limiting pair
(H_(I_d),G_(I_d)).

Its first moment is
  ∫λ dμ_d(λ)
    =(1/d)Σ_n Λ(n)ℓ_(I_d)(n).

A sufficient condition for tightness of (μ_d) on [0,∞) is
  sup_d (1/d)Σ_n Λ(n)ℓ_(I_d)(n)<∞.

This is the exact remaining estimate. The elementary inequalities
0≤ℓ≤1 and Σℓ=d do not imply it, because Λ is unbounded.
The bound Λ(n)≤log n only changes the problem to a uniform logarithmic
moment estimate for the leverage distributions.

## 6. Important distinction: N-limit versus d-limit

For every fixed d, the truncation limit N→∞ is controlled by absolute
convergence and positive definiteness.

The unresolved problem is the subsequent limit d→∞. The fixed-block
prime-witness constants depend on I_d and give no uniform-in-d control.

No convergence of μ_d, no tightness, and no limiting spectral law is
claimed here.

## 7. Next possible arithmetic input

The prime number theorem suggests comparing the weighted measure
  Σ_n Λ(n)n^(-3)δ_(n^(-2),log n)
with the unweighted measure
  Σ_n n^(-3)δ_(n^(-2),log n)
after smoothing in the logarithmic coordinate.

For fixed smooth test functions, summatory Mangoldt asymptotics may
control this comparison. Extending it uniformly to the growing
polynomial feature spaces is a separate estimate and must not be
assumed from the PNT alone.

No AHVRPNT zero-measure identification, P-admission, numerical
algebraic independence, or OZDI consequence is asserted.

No Lean compilation, worker submission, or kernel verification is claimed.
