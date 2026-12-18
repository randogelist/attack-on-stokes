# CS08_EXISTING_CS04_FUSION_REUSE

**Parent:** CS08_FDSP2_DERIVATIVE_ENHANCED_FIBERS
**Integration target:** existing CS04PerfectFusion and CS03 RCBlockNowhereDense interfaces
**Status:** superseded in scope by CS08_FULL_CARRIER_FUSION_CORRECTION.md.
**Purpose:** inspect the existing CS04 fusion interface; do not infer arbitrary-perfect-carrier nowhere-density from full-code nowhere-density.

## 1. Enhanced index type

Define
  EnhancedIndex :=
    {χ : PrimitiveDirichletCharacter} ×
    {k : ℕ // 1≤k} × ℕ × ℕ,
with coordinates (χ,k,m,q).

The existing Royal Court fusion expects the index type
  DirichletLIndex = (χ : PrimitiveDirichletCharacter) ×
                    {w : ℕ // 1≤w}.

These two types are explicitly equivalent: for each fixed χ, the
positive natural w can encode the triple (k,m,q), since
  ℕ ≃ ℕ×ℕ×ℕ
via iterated Cantor pairing and unpairing. The condition k≥1 is
handled by encoding k-1.

Choose the standard pairing bijection
  pair3 : ℕ×ℕ×ℕ ≃ ℕ.
Define
  encode(k,m,q)=pair3(k-1,m,q)+1,
  decode(w)=let (a,m,q):=pair3⁻¹(w-1); (a+1,m,q).

Then encode and decode are mutual inverses. Keeping χ unchanged gives
  enhancedIndexEquiv :
    DirichletLIndex ≃ EnhancedIndex
(or its symmetric orientation).

No cardinality argument or enumeration assumption is needed once the
explicit Nat pairing equivalence is used.

## 2. Reindexed enhanced readout

Let V_(χ,k,m,q)(x) be the concrete FDSP₂ mixed derivative specialization
at s=0,t=1 with shift 2k+1.

Define
  F_CS08(x,i) = V_(enhancedIndexEquiv(i))(x),
for i : DirichletLIndex.

Because enhancedIndexEquiv is bijective, the family
  i ↦ F_CS08(x,i)
is exactly the full enhanced family, merely reindexed.

Algebraic independence is invariant under bijective reindexing:
  AlgebraicIndependent K (F_CS08(x,·) over P)
is equivalent to algebraic independence of the enhanced family.

Likewise, every finite polynomial relation in the existing
MvPolynomial (Fin n × DirichletLIndex) variables corresponds bijectively
to one in the enhanced variables.

## 3. Index recoding is optional, not the main integration route

The proposed explicit index equivalence remains available, but it is not required for the full-carrier theorem. The enhanced index is itself countable, so its finite polynomial relations can be scheduled directly.

## 4. Why the existing CS04 wrapper cannot yet be used

The existing CS04PerfectFusion wrapper requires RCBlockNowhereDense on every supplied perfect carrier Q. The CS08 binary argument only proves nowhere-density on the full code space and its finite products. An arbitrary perfect Q can lie inside an ambient nowhere-dense relation set. Therefore this wrapper cannot be invoked from the current CS08 result.

## 5. Correct reuse: generic fusion core

The existing declaration is:

  CS04PerfectFusion K :=
    ∀ F : ℝ → DirichletLIndex → ℂ, ∀ Q : Set ℝ,
      RCCantorCopy Q →
      RCBlockNowhereDense K F Q →
      ∃ P⊆Q, RCCantorCopy P ∧
        AlgebraicIndependent K (rcFamily F P).

The existing native-provider source cs04_perfectFusion_native
implements this generic fusion by:
  - countably scheduling all finite-block polynomials;
  - converting them to closed nowhere-dense relations;
  - constructing nested binary Cantor levels;
  - avoiding every relation at a sufficiently late level;
  - taking branch limits and recovering joint algebraic independence.

The provider does not depend on the semantic meaning of DirichletLIndex.
It only uses its countability to enumerate the polynomial variables.
After the explicit index equivalence, the same provider applies to CS08.

Thus no new Mycielski theorem or Cantor fusion engine is required.

## 4. New CS08 nowhere-dense provider

Define F_CS08 as in §2. Prove:
  RCBlockNowhereDense K F_CS08 Q
for every compact perfect Q contained in H(b,σ).

The proof uses:
  (a) the exact enhanced-coordinate affine digit formula;
  (b) the tail coefficient-row nondegeneracy theorem;
  (c) binary subset-sum unisolvence;
  (d) continuity of every enhanced coordinate.

This replaces the old CS03 provider's KX05 single-block donor. The
new CS08 provider is independent of the old KX05 fiber theorem for
these enhanced coordinates.

Once this typeclass-free proposition is proved, pass it directly to
  cs04_perfectFusion_native K.

## 6. Correct CS08 full-carrier route

Use cs04_countable_fusion directly with X=H(b,σ), which is compact, complete and perfect. Schedule the closed nowhere-dense relations on finite products of the full carrier, indexed by finite polynomials over the countable enhanced index. The resulting perfect set lies in H(b,σ). This does not give the arbitrary analytic-subset version.

See CS08_FULL_CARRIER_FUSION_CORRECTION.md for the precise scope and remaining obligations.

## 7. Evidence boundary

The current CS04 fusion source is prepared and not natively verified. Reusing its generic core does not promote its evidence status.

No Lean compilation, worker submission, or kernel verification is claimed.
