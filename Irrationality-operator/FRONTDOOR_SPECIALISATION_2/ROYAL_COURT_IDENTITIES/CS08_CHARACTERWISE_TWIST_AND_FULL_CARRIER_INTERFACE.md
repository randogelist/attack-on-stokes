# CS08_CHARACTERWISE_TWIST_AND_FULL_CARRIER_INTERFACE

**Parent:** CS08_FULL_CARRIER_FUSION_CORRECTION
**Purpose:** correct the FDSP2 specialization semantics and specify the actual Lean-facing fusion interface.
**Status:** exact characterwise definition and interface derived; Lean source pending.

## 1. Critical correction: the twist varies with the character

FDSP2's Jet is evaluated relative to one fixed Twist ω.
The Royal Court family varies the primitive character χ across its
coordinate index. Therefore it is not one instance of
jetValue untwisted or one instance of
FDSP2_HYPERTRANSCENDENCE_CHARACTER.

The correct coordinate is characterwise:
  J_(χ,k,m,q,c)
    = jetValue (characterTwist χ) (weightFunction b c)
        (jetLabel(k,m,q)) 0,

where
  jetLabel(k,m,q).h = (2k+1 : ℕ) as ℂ,
  jetLabel(k,m,q).t = 1,
  jetLabel(k,m,q).m = m,
  jetLabel(k,m,q).l = q.

Each χ has its own fixed twist, exactly as the public
FDSP2_HYPERTRANSCENDENCE_CHARACTER specialization does.

The finite coefficient-rank proof does not require one common
character twist. It uses only the ordinary-row subfamily of
prime_rows_independent for one fixed parent twist, for example
untwisted. In Family.lean, all primitive characters already occur
as labels of the ordinary rows. Restricting that theorem to .inr
ordinary labels gives the required independence of
  n ↦ χ(n)(-log n)^m n^(-2k-3)
over primes, simultaneously for all primitive χ.

Thus:
- the actual enhanced readout uses characterTwist χ coordinatewise;
- the coefficient-rank donor uses the ordinary-row restriction of
  prime_rows_independent untwisted;
- these are compatible but are not the same single deformed family.

## 2. Exact FDSP2 jet specialization

For the FDSP2 weight
  A_c(z)=weightFunction b c z
        =1+Σ_(ℓ≥0) a_ℓ z^(ℓ+1),
with
  a_ℓ=c(ℓ)/denom(b,ℓ+1),

the actual transform is
  transform (characterTwist χ) A_c (s,t)
    =Σ_(n≥1)χ(n)A_c(t/n²)n^(-s).

The coordinate
  J_(χ,k,m,q,c)
is the concrete analytic representative
  ∂_s^m ∂_t^q transform(characterTwist χ,A_c,s+2k+1,t)
evaluated at s=0,t=1.

Its value is
  L^(m)(2k+1,χ)                  if q=0,
  0                              if q>0,
plus
  Σ_(ℓ≥0) a_ℓ(ℓ+1)_(q)
      L^(m)(2k+2ℓ+3,χ).

The exact coefficient is
  C_(χ,k,m,q)(ℓ)
    =(ℓ+1)_(q)L^(m)(2k+2ℓ+3,χ).

The Jet object itself is
  {h=2k+1, t=1, m=m, l=q}.
Its jetValue is a function of the residual argument s; the Royal
Court coordinate is its value at s=0 on the concrete analytic
representative. This evaluation is valid because Re(s+2k+1)>1
near s=0. It is not an evaluation operation on an abstract germ
defined only on an unspecified far-right half-plane.

## 3. Enhanced index and countability

Use the compact type
  CS08Index := DirichletLIndex × ℕ × ℕ.

The first component stores the primitive character and positive k;
the remaining components store m and q. This type is countable by
the existing countability instance for DirichletLIndex.

No encoding of three natural numbers into one weight is needed.

## 4. Readout on the full carrier

For fixed b,σ and the existing homeomorphism
  rcCodeHomeomorph b σ hb hs ht :
    FrontdoorCode b σ ≃ₜ H b σ,

define on x∈H b σ:
  CS08Readout(x,(i,m,q))
    = J_(i.primitive,k=i.weight,m,q,c(x)).

The characterwise twist is characterTwist i.primitive.

Each coordinate is continuous on H:
  - code digits have the product topology;
  - the derivative-enhanced digit series has a summable uniform
    majorant, bounded by a constant times
      (ℓ+1)^q / denom(b,ℓ);
  - the code-to-H map is a homeomorphism.

Therefore every finite polynomial evaluation on a finite product
of H is continuous, so its zero relation is closed.

## 5. Full-carrier nowhere-density

For each finite set of enhanced coordinates and each nonzero
polynomial, the tail-rank theorem supplies arbitrarily late invertible
coefficient blocks. The binary subset-sum unisolvence construction
then proves that the polynomial zero relation has empty interior in
the full finite product H^n.

This statement is about the full carrier H and its finite products.
It is not a statement about every arbitrary perfect subset Q⊂H.

## 6. Reuse the existing generic CS04 core

Take X := H b σ as a subtype of ℝ.

Existing FRONTDOOR source provides:
  compact_H_of_variable_tail b hb : IsCompact (H b σ),
  perfect_H_of_variable_tail b hb : Perfect (H b σ).

Since X is a compact metric space, it is complete. It is nonempty
because the all-ones admissible code gives a point in H.

Every nonempty open U⊂X is nontrivial: apply
  cs03_perfect_open_uncountable (H b σ)
    (perfect_H_of_variable_tail b hb)
to obtain that U is uncountable, hence contains two distinct points.

For each n and nonzero polynomial
  p : MvPolynomial (Fin (n+1) × CS08Index) K,
define its zero relation R_p⊂X^(n+1). The continuity result makes R_p
closed; full-product binary unisolvence makes it nowhere dense.

The relation type is countable because K and CS08Index are countable,
and every multivariate polynomial has finite support. Enumerate these
relations by R:ℕ→RCClosedRelation X.

Now apply the existing generic theorem
  cs04_countable_fusion
with X and R. It returns a continuous injective Cantor map into X
avoiding every scheduled relation on every tuple of distinct branches.

The existing cs04_cantorCopy_range gives a compact perfect range of
cardinality continuum. Finite-block relation avoidance yields joint
algebraic independence of the full family indexed by P×CS08Index.

## 7. Exact target and non-claims

The resulting new endpoint is:
  ∃ P⊂H(b,σ), RCCantorCopy(P), and
  AlgebraicIndependent K
    (fun z : P×CS08Index => CS08Readout(z.1,z.2)).

This is the full-carrier theorem. It does not assert the same conclusion
inside every uncountable analytic subset of H.

It also does not identify all coordinatewise character twists with one
fixed-twist FDSP2 family, and does not infer differential-algebraic
independence over ℂ(s) from numerical specialization independence.

No Lean compilation, worker submission, or kernel verification is claimed.
