# CS08_EXPONENTIAL_POLYNOMIAL_UNIQUENESS_SHARP_LEMMA

**Target:** CS08 tail-rank formalization.
**Status:** complete elementary proof on paper; Lean encoding pending.
**Role:** isolate the only new analytic uniqueness lemma from FDSP2 and Royal Court.

## 1. Abstract statement

Let Q,L∈ℕ. For each n≥1 let P_n∈ℂ[X] have degree at most Q. Let b_n≥0 satisfy
  Σ_(n≥1)b_n<∞.
Assume there is C>0 such that for every n≥1 and every integer ℓ≥L,
  |P_n(ℓ)|≤C b_n(ℓ+1)^Q.
Assume also that
  Σ_(n≥1)n^(-2ℓ)P_n(ℓ)=0
for every integer ℓ≥L, with absolute convergence of each series.

Then
  P_n=0 for every n≥1.

No multiplicativity, character, or Dirichlet-series structure is needed in this lemma.

## 2. Least nonzero index

Suppose not. Let n₀ be the least positive integer with P_(n₀)≠0. For every ℓ≥L, multiply the vanishing identity by n₀^(2ℓ):
  P_(n₀)(ℓ)
   =-Σ_(n>n₀)(n₀/n)^(2ℓ)P_n(ℓ).

For n>n₀,
  n₀/n≤n₀/(n₀+1)<1.
Write
  θ=n₀/(n₀+1)∈(0,1).
For ℓ≥L,
  (n₀/n)^(2ℓ)
   =(n₀/n)^(2(ℓ-L))(n₀/n)^(2L)
   ≤θ^(2(ℓ-L))(n₀/n)^(2L)
   ≤θ^(2(ℓ-L)).

Thus
  |P_(n₀)(ℓ)|
   ≤C(ℓ+1)^Q θ^(2(ℓ-L))
       Σ_(n>n₀)(n₀/n)^(2L)b_n
   ≤C B θ^(-2L)(ℓ+1)^Q θ^(2ℓ),
where B=Σ_n b_n<∞. Since 0<θ<1,
  (ℓ+1)^Q θ^(2ℓ)→0.
Therefore P_(n₀)(ℓ)→0 along the integer tail.

## 3. Explicit lower bound for a nonzero complex polynomial

This last contradiction can be made fully quantitative without invoking an unspecified polynomial-asymptotic theorem.

Write
  P(X)=a_d X^d+Σ_(r<d)a_r X^r,
where a_d≠0 and d=degree(P).

If d=0, then |P(ℓ)|=|a₀|>0 for every ℓ.

If d≥1, put
  B_P=Σ_(r<d)|a_r|.
For every real x≥1,
  |Σ_(r<d)a_r x^r|≤B_P x^(d-1).
Choose x≥max(1,2B_P/|a_d|). Then
  |P(x)|
   ≥|a_d|x^d-B_Px^(d-1)
   ≥(|a_d|/2)x^d
   ≥|a_d|/2.
Hence every sufficiently large integer ℓ satisfies
  |P(ℓ)|≥δ_P,
where δ_P=|a_d|/2>0 (or δ_P=|a₀| in degree zero).

This contradicts |P_(n₀)(ℓ)|→0. Therefore no such n₀ exists and all P_n vanish.

## 4. CS08 instantiation

For a finite enhanced label set I⊂{(χ,k,m,q)}, suppose
  Σ_(i∈I) α_i C_i(ℓ)=0 for all ℓ≥L,
where
  C_i(ℓ)=(ℓ+1)_(q_i)L^(m_i)(2k_i+2ℓ+3,χ_i).

Expand
  L^(m)(s,χ)=Σ_(n≥1)χ(n)(-log n)^m n^(-s).
Then
  P_n(X)=Σ_q (X+1)_(q) A_(n,q),
  A_(n,q)=Σ_(i:q_i=q)
      α_iχ_i(n)(-log n)^(m_i)n^(-(2k_i+3)),
and the relation is
  Σ_(n≥1)n^(-2ℓ)P_n(ℓ)=0.

Let Q=max_i q_i and M=max_i m_i. Since k_i≥1 and |χ_i(n)|≤1,
  |P_n(ℓ)|
   ≤C_I(ℓ+1)^Q n^(-5)(1+log n)^M.
The majorant
  b_n=n^(-5)(1+log n)^M
is summable. Therefore the abstract lemma gives P_n=0 for all n.

The polynomials (X+1)_(q) have distinct degrees and leading coefficient one, so A_(n,q)=0 for every n,q. Restrict n to primes and invoke the ordinary-row restriction of FDSP2 prime_rows_independent via
  (χ,k,m)↦Ordinary(χ,2k+3,m).
This forces every α_i=0.

## 5. Formalization interface

The Lean theorem should avoid encoding the entire CS08 expression at once. Recommended abstract signature:

  theorem cs08_exponential_polynomial_unique
      (Q L : ℕ)
      (P : ℕ → Polynomial ℂ)
      (b : ℕ → ℝ)
      (hb_nonneg : ∀ n, 0 ≤ b n)
      (hb_sum : Summable b)
      (hdegree : ∀ n, (P n).natDegree ≤ Q)
      (hbound : ∃ C>0, ∀ n ℓ, L≤ℓ →
        ‖(P n).eval (ℓ:ℂ)‖ ≤ C*b n*(ℓ+1)^Q)
      (hvanish : ∀ ℓ, L≤ℓ →
        ∑' n : ℕ, ((n+1:ℂ)^(-2*ℓ))*(P (n+1)).eval (ℓ:ℂ)=0) :
      ∀ n, P (n+1)=0

The exact casts and exponent convention can be adjusted to the repository's natural-number-indexed Dirichlet series. The proof should:
1. choose the least positive n with P_n≠0;
2. derive the exponentially decaying upper bound;
3. prove the explicit polynomial lower bound from its leading coefficient;
4. contradict the two bounds.

A useful simplification is to prove a subsidiary lemma:
  nonzero_polynomial_eventually_bounded_below
for evaluation on natural numbers. It is independent of the exponential series.

## 6. Evidence boundary

This completes the generic mathematical proof with an explicit lower bound for nonzero polynomials. It remains unformalized. The CS08 tail-rank conclusion remains conditional on the existing FDSP2 prime-row theorem and its exact native evidence receipt.

No RH, QQRH, PNT, or zero-location premise is used. No Lean compilation, worker submission, or kernel verification is claimed.
