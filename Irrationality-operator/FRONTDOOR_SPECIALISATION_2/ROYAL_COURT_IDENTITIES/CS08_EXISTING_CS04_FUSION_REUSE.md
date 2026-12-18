# CS08_EXISTING_CS04_FUSION_REUSE

**Parent:** CS08_FDSP2_DERIVATIVE_ENHANCED_FIBERS
**Integration target:** existing CS04PerfectFusion and CS03 RCBlockNowhereDense interfaces
**Status:** exact index-recoding design derived; Lean adapter pending.
**Purpose:** avoid duplicating the Royal Court fusion engine.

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

## 3. Reuse the exact existing CS04 fusion interface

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

## 5. Resulting root theorem

The existing cs04_of_providers is specialized with:
  hInterior := cs08_enhanced_emptyInterior
  hAnalytic  := existing CS04AnalyticCantor
  hFusion    := cs04_perfectFusion_native K
  F          := F_CS08.

This yields a compact perfect P⊂S such that the enhanced family
  {V_(χ,k,m,q)(x): x∈P, χ,k,m,q}
is algebraically independent over K.

The analytic Cantor extraction remains the existing CS04 provider.
The generic perfect fusion remains the existing CS04 provider.
Only the CS03 nowhere-dense provider is replaced.

## 6. Important logical boundary

This establishes a route to a new derivative-enhanced Royal Court
theorem. It does not automatically strengthen the frozen
KINGS_CARDINAL_SPECTRUM_THEOREM, whose exact spectrum conclusions are
defined using the original rcReadout family.

To obtain the enhanced theorem, state a separate public endpoint whose
family is F_CS08. If desired, cardinal-spectrum consequences can then
be developed separately for the reindexed enhanced family.

The current CS04 fusion source is prepared and not natively verified.
Reusing it in a new endpoint does not promote its evidence status.

## 7. Formalization tasks

1. Define EnhancedIndex and prove the explicit Nat-pairing equivalence.
2. Define F_CS08 by reindexing the enhanced value family.
3. Prove reindexing equivalence for finite-block polynomial evaluations.
4. Prove continuity of F_CS08 coordinates on the code/readout carrier.
5. Prove the enhanced RCBlockNowhereDense provider from binary
   unisolvence.
6. Apply the existing cs04_perfectFusion_native.
7. State a separate CS08 public theorem; do not overwrite the frozen
   Royal Court root.
8. Native-compile and kernel-check the new opt-in target on the
   authorized E worker.

No Lean compilation, worker submission, or kernel verification is claimed.
