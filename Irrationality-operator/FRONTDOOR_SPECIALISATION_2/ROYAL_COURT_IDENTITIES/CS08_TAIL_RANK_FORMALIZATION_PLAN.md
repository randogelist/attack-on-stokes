# CS08_TAIL_RANK_FORMALIZATION_PLAN

**Target:** CS08 tail coefficient rank.
**Donor:** CS08_ORDINARY_ROW_DONOR.lean.
**Status:** exact reduction to one generic exponential-polynomial uniqueness lemma; source-only plan, not compiled.
**No new analytic conjecture is introduced.**

## 1. Exact target statement

For a finite set I of distinct labels (χ,k,m,q), define
  C_i(ℓ)=(ℓ+1)_(q_i) L^(m_i)(2k_i+2ℓ+3,χ_i).

The desired theorem is
  ∀ L, LinearIndependent ℂ
    (fun i:I => fun ℓ:{n:ℕ // L≤n} => C_i(ℓ.val)).

Equivalently, for d=|I|, every tail column family
  ℓ↦(C_i(ℓ))_(i∈I)
spans Fin d → ℂ.

## 2. Reduce to one generic uniqueness lemma

For a proposed relation α_i, define for each n≥1
  A_(n,q)=Σ_(i:q_i=q)
     α_i χ_i(n)(-log n)^(m_i)n^(-(2k_i+3)),
and
  P_n(X)=Σ_q A_(n,q)(X+1)_(q).

The relation on the tail becomes
  ∀ℓ≥L, Σ_(n≥1) n^(-2ℓ)P_n(ℓ)=0.

The only analytic uniqueness lemma required is:

**ExponentialPolynomialDirichletUniqueness.**
Suppose Q∈ℕ, P_n∈Polynomial ℂ, deg(P_n)≤Q, and there is a summable
majorant b_n≥0 such that
  ‖P_n(ℓ)‖≤b_n(ℓ+1)^Q
for every n and every integer ℓ≥L.
If
  Σ_n n^(-2ℓ)P_n(ℓ)=0
for every integer ℓ≥L, then P_n=0 for every n.

Proof: choose least n₀ with P_n₀≠0, multiply by n₀^(2ℓ), and use
  Σ_(n>n₀)(n₀/n)^(2ℓ)b_n
   ≤(n₀/(n₀+1))^(2(ℓ-L))
      Σ_(n>n₀)(n₀/n)^(2L)b_n.
The right side is bounded by a constant times an exponentially
decaying factor. Hence P_n₀(ℓ)→0, impossible for a nonzero polynomial.

For CS08 one can take
  b_n=C_I n^(-5)(1+log n)^M,
which is summable.

## 3. Separate q and invoke the exact donor

Once P_n=0, the polynomials
  (X+1)_(q), q=0,...,Q
are linearly independent because they have distinct degrees and
leading coefficient one. Thus A_(n,q)=0 for all n,q.

Fix q and restrict n to primes p:
  Σ_(i:q_i=q) α_i χ_i(p)(-log p)^(m_i)p^(-(2k_i+3))=0.

The CS08 ordinary-row index is (DirichletLIndex(χ_i,k_i),m_i), and
the corresponding Ordinary row has:
  χ=χ_i,
  h=2k_i+3,
  m=m_i.

The source lemma
  cs08_ordinary_prime_rows_independent
therefore forces all α_i in this q-block to vanish. Vary q.

This step uses only the ordinary-row restriction of
prime_rows_independent; no characterwise mixed-row independence is
being assumed.

## 4. Lean decomposition

Prepare the proof as five independently reviewable declarations:

1. cs08_dirichlet_derivative_expansion
   Rewrite each L-derivative as its absolutely convergent Dirichlet
   series at real part at least 5.

2. cs08_polynomial_coeff_bound
   Prove the uniform estimate
     ‖P_n(ℓ)‖≤C_I(ℓ+1)^Q n^(-5)(1+log n)^M.

3. cs08_exponential_polynomial_uniqueness
   Prove the least-index separation lemma above. This is independent
   of Dirichlet characters and FDSP2.

4. cs08_falling_factorial_coefficients_zero
   From P_n=0, recover every A_(n,q)=0 using distinct polynomial degrees.

5. cs08_tail_rank
   Restrict to prime n and invoke
   cs08_ordinary_prime_rows_independent.

The finite-dimensional tail-column basis extraction then follows from
linear algebra: if the columns do not span, a nonzero linear functional
annihilates all of them, contradicting tail linear independence.

## 5. Formalization simplification

Do not expand all complex character arithmetic inside the exponential
separation lemma. It should only know:
- P_n : ℕ → Polynomial ℂ;
- a uniform degree bound;
- a summable coefficient majorant;
- the vanishing Dirichlet-weighted sum.

All FDSP2-specific content belongs in the final specialization theorem.

Likewise, do not prove all-n coefficient row independence by hand.
After P_n=0, the ordinary-row donor already supplies the exact prime
independence needed.

## 6. Evidence boundary

The mathematical reduction is complete on paper, conditional on the
existing FDSP2 prime-row theorem. The Lean source CS08_ORDINARY_ROW_DONOR
is only a prepared adapter and is not compiled. The generic
exponential-polynomial uniqueness lemma has not yet been encoded.

No analytical hypothesis beyond absolute convergence and the existing
prime-row theorem is required. No RH, QQRH or PNT input is used.

No worker submission, compilation or kernel verification is claimed.
