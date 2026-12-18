# CS08_PRIME_DONOR_REUSE_AUDIT

**Target:** CS08 tail coefficient rank.
**Pinned donor:** FDSP2_HYPERTRANSCENDENCE/Spine/Family.lean at c82cc4f4.
**Status:** source-level dependency map audited; no native evidence promotion.

## 1. What the parent theorem actually proves

The pinned theorem is
  NumberTheory.FrontdoorSpecialisation2.Hyper.prime_rows_independent

with conclusion
  LinearIndependent ℂ
    (fun i : Row => fun p : Nat.Primes =>
      twistedRow ω b c i p.val).

Its proof has four relevant stages:
1. Restrict a proposed finite relation to primes congruent to 1 modulo a common level. The twist is 1 on that class.
2. Collect the jet and ordinary modes.
3. Prove every jet coefficient vanishes using the lag/dilation argument.
4. The remaining ordinary relation is tested on all unit residue classes; character_relation separates distinct primitive characters.

Therefore, restricting the theorem to the ordinary summand is valid. For ordinary rows, twistedRow is exactly rowCoeff, which is ordinaryCoeff and is independent of the chosen parent twist and code.

## 2. Exact CS08 row map

For fixed q, a CS08 label is (χ,k,m,q). Define
  Φ_q(χ,k,m) = Sum.inr ⟨χ, (2k+3 : ℕ), m⟩.

Its ordinary coefficient at a prime p is
  (-log p)^m χ(p) p^(-(2k+3)),
up to commuting scalar factors. This is exactly the q-block coefficient
  χ(p)(-log p)^m p^(-(2k+3)).

The map Φ_q is injective:
- equality of ordinary rows gives equality of χ;
- equality of h gives 2k+3=2k'+3, hence k=k';
- equality of m gives m=m'.

Consequently, LinearIndependent.comp Φ_q Φ_q_injective supplies the fixed-q prime-row independence needed after falling-factorial separation.

## 3. Why the parent twist can be fixed

prime_rows_independent ω proves independence for every fixed ω. On ordinary rows, twistedRow ω b c (.inr u)=rowCoeff b c (.inr u), and rowCoeff on .inr is ordinaryCoeff u. The value is independent of ω, b and c.

Thus choose ω=untwisted and any admissible code, e.g. the all-ones code. This is only a way to instantiate the theorem; the ordinary-row conclusion itself has no deformation dependence.

The CS08 readout remains characterwise, using characterTwist χ for each enhanced coordinate. Do not conflate this with the fixed parent twist used in the coefficient-rank donor.

## 4. Exact analytic uniqueness interface

After expanding L-derivatives, a finite tail relation becomes
  ∀ ℓ≥L, Σ_(n≥1) n^(-2ℓ)P_n(ℓ)=0,
where
  P_n(X)=Σ_q A_(n,q)(X+1)_(q).

For Q=max q and M=max m, there is C such that
  ‖P_n(ℓ)‖≤C(ℓ+1)^Q n^(-5)(1+log n)^M.

The sequence b_n=n^(-5)(1+log n)^M is summable. If n₀ is the least index with P_n₀≠0, then
  ‖P_n₀(ℓ)‖
   ≤C(ℓ+1)^Q (n₀/(n₀+1))^(2ℓ)
        Σ_(n>n₀)n^(-5)(1+log n)^M.
This tends to zero, contradiction. Hence all P_n vanish.

The falling-factorial polynomials (X+1)_(q) are linearly independent by their distinct degrees, so every A_(n,q)=0. Restricting n to primes and applying §2 gives all relation coefficients zero.

## 5. Formalization split

The smallest robust Lean dependency split is:

A. cs08_exponential_polynomial_unique
   Generic sequence/polynomial theorem, no number theory.

B. cs08_falling_factorial_separate
   Coefficient extraction from a polynomial identity.

C. cs08_fixed_q_prime_relation
   Instantiate the exact Ordinary row map and invoke the parent
   prime-row theorem.

D. cs08_tail_rank
   Combine A–C and convert tail linear independence to a finite
   invertible digit block.

The existing CS08_ORDINARY_ROW_DONOR.lean is a prepared source
adapter for C. It is not compiled.

## 6. Evidence boundary

The mathematical donor reuse is exact at source level. The historical
native result for the FDSP2 package remains subject to the request-bound
receipt/source-closure reconciliation recorded in
CS08_FDSP2_PARENT_EVIDENCE_PIN_AUDIT.md.

No CS08 compilation, worker submission, or kernel verification is claimed.
