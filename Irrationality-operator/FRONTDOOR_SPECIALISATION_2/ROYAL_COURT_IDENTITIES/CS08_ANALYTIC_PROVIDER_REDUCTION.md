# CS08_ANALYTIC_PROVIDER_REDUCTION

**Target:** prove CS08FullCarrierNowhereDense for the actual characterwise FDSP2 readout.
**Source adapter:** CS08_ORDINARY_ROW_DONOR.lean.
**Status:** exact reduction and quantitative majorants derived on paper; Lean proofs pending.
**Scope:** b≥2 and 0≤σ≤1.

## 1. Exact specialization formula from FDSP2 source

For a code c, let
  A_c(z)=weightFunction b c z
        =1+Σ_(j≥0) a_j z^(j+1),
  a_j=c(j)/denom(b,j+1).

For i=(χ,k,m,q), the public coordinate is
  V_i(c)=jetValue (characterTwist χ) A_c
           {h=2k+1,t=1,m=m,l=q} 0.

The source theorem Mixed.mixed_eval identifies this with the Dirichlet series whose coefficient at n is
  χ(n)(-log n)^m
  [iteratedDeriv q A_c(1/n²)/(n²)^q]
  n^(-(2k+1)).

Use Weight.weight_iteratedDeriv_hasSum and the coefficient identity
  coeff b c 0=1,
  coeff b c (j+1)=c(j)/denom(b,j+1).

After reindexing, the exact value is
  V_(χ,k,m,0)(c)
    = L^(m)(2k+1,χ)
      + Σ_(j≥0) [c(j)/denom(b,j+1)]
          L^(m)(2k+2j+3,χ).

For q>0,
  V_(χ,k,m,q)(c)
    = Σ_(j≥0) [c(j)/denom(b,j+1)]
        (j+1)_(q) L^(m)(2k+2j+3,χ),
where (j+1)_(q) is the falling factorial and is zero for q>j+1.

Equivalently, with δ_(q,0) the Kronecker delta:
  V_i(c)=B_i+Σ_j c(j) C_i(j)/denom(b,j+1),
  B_i=δ_(q,0)L^(m)(2k+1,χ),
  C_i(j)=(j+1)_(q)L^(m)(2k+2j+3,χ).

This is the affine digit formula needed by the binary argument.

## 2. Tail coefficient rank: exact FDSP2 donor

Fix a finite set I of distinct enhanced labels and a tail L.
Suppose
  Σ_(i∈I) α_i C_i(j)=0 for every j≥L.

Expanding the L-derivatives gives
  Σ_(n≥1) n^(-2j) P_n(j)=0,
where
  P_n(X)=Σ_q (X+1)_(q) A_(n,q),
  A_(n,q)=Σ_(i:q_i=q)
    α_i χ_i(n)(-log n)^(m_i)n^(-(2k_i+3)).

The uniform bound
  |P_n(j)|≤C_I(j+1)^Q n^(-5)(1+log n)^M
holds for finite I, Q=max q_i and M=max m_i.

Choose the least n₀ with P_(n₀) nonzero. Multiplication by n₀^(2j) gives
  |P_(n₀)(j)|≤C'_I(j+1)^Q
       (n₀/(n₀+1))^(2j),
which tends to zero. A nonzero polynomial cannot tend to zero along
the positive integers. Hence every P_n is identically zero.

The falling-factorial polynomials (X+1)_(q) have distinct degrees and
leading coefficient one, so A_(n,q)=0 for every n,q.

For fixed q, restrict to prime n=p:
  Σ_(i:q_i=q) α_i χ_i(p)(-log p)^(m_i)
      p^(-(2k_i+3))=0.

These are precisely the ordinary FDSP2 prime rows with
  Ordinary.χ=χ_i,
  Ordinary.h=2k_i+3,
  Ordinary.m=m_i.

The new source adapter CS08_ORDINARY_ROW_DONOR.lean isolates the
ordinary-row restriction of Family.prime_rows_independent using the
fixed untwisted parent. The ordinary summand is independent of the
parent twist. Its index map is
  (DirichletLIndex(k,χ),m) ↦ Ordinary(χ,2k+3,m).

For each fixed q the enhanced labels map injectively to these ordinary
rows. Thus every α_i=0. This proves tail row independence and
arbitrarily late invertible finite digit blocks, conditional only on
the exact FDSP2 prime-row theorem and its hypotheses.

## 3. Continuity: uniform majorant

For every primitive χ, |χ(n)|≤1. For k≥1 and j≥0,
  2k+2j+3≥5.

Therefore, for fixed m,
  |L^(m)(2k+2j+3,χ)|
    ≤ M_m := Σ_(n≥1)(log n)^m/n^5 < ∞,
uniformly in χ,k,j.

Also
  0≤(j+1)_(q)≤(j+1)^q,
and admissibility gives
  c(j)/denom(b,j+1)≤1/denom(b,j)
through the existing FRONTDOOR variable-term bound.

Hence every enhanced digit term is bounded uniformly over all codes by
  M_m (j+1)^q / denom(b,j).

The denominator grows like b^(3^(j+1)); thus this majorant is summable.
The uniform Weierstrass/M-test proves continuity of every V_i on the
compact code space. Transport through rcCodeHomeomorph proves
continuity on H(b,σ).

Formalization should reuse the existing denominator-growth lemmas and
FDSP2 coefficient summability infrastructure rather than reprove
entire-function convergence.

## 4. Finite-product binary unisolvence

Let p be a nonzero polynomial involving finitely many enhanced labels
J and n parameter blocks. The output space is
  E=(ℂ^J)^n, of complex dimension D=n·|J|.

For each parameter block r and digit position j, changing c_r(j)
from 1 to 2 changes the E-vector by
  v_(r,j)=(0,...,0, C_i(j)/denom(b,j+1) for i∈J,0,...,0),
with the nonzero block in position r.

Tail rank says that for every tail and every r, the vectors
  (C_i(j)/denom(b,j+1))_(i∈J)
span ℂ^J. Thus, at each stage, choose |J| fresh positions in each
parameter block giving a basis. Across all blocks these D vectors
form a basis of E.

Define S₀={0} and
  S_(d+1)=S_d ∪ ⋃_(r=1)^D (S_d+v_r).

Every point in S_d is realized by binary choices at the selected
positions: at each stage at most one selected digit in the stage is
changed from 1 to 2.

Induction on d shows S_d is unisolvent for complex polynomials of
total degree at most d. If P vanishes on S_(d+1), each finite
difference Δ_(v_r)P vanishes on S_d and is therefore zero. P is
invariant under translations by a basis of E, hence is constant;
P(0)=0 forces P=0.

For an arbitrary code cylinder, freeze all unselected digits and
the finite prefix. The same argument applies to the translated
polynomial. Therefore every nonzero finite-block polynomial zero
set has empty interior in the full carrier product H(b,σ)^n.

## 5. Provider theorem to implement

The exact Lean theorem is already declared in
CS08_FULL_CARRIER_PERFECT_INDEPENDENCE.lean:

  CS08FullCarrierNowhereDense K
    (cs08Readout b σ hb hs ht) b σ

It should be proved by four named lemmas:
1. cs08_coordinate_continuous: the uniform majorant in §3.
2. cs08_tail_rank: §2 using cs08_ordinary_prime_rows_independent.
3. cs08_binary_unisolvent: finite-dimensional difference induction.
4. cs08_multiblock_empty_interior: direct-sum basis construction in H^n.

Closedness then follows by continuity of finite polynomial evaluation.

## 6. Important evidence correction

The adapter CS08_ORDINARY_ROW_DONOR.lean is prepared source, not a
verified theorem. Its purpose is to make the arithmetic donor explicit.
The actual tail-rank proof still needs the infinite-series exponential
remainder and falling-factorial separation encoded in Lean.

The actual CS08Readout definition is characterwise and uses
characterTwist χ. The coefficient donor uses the ordinary-row summand
of prime_rows_independent untwisted. These are deliberately distinct
roles; do not identify the full characterwise mixed-row family with
one fixed twist.

No compilation, worker submission, or kernel verification is claimed.
