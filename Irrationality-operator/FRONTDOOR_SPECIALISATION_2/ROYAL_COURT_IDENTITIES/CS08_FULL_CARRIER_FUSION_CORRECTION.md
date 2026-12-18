# CS08_FULL_CARRIER_FUSION_CORRECTION

**Target:** derivative-enhanced Royal Court independence on the full FRONTDOOR carrier.
**Correction to:** CS08_EXISTING_CS04_FUSION_REUSE.md.
**Status:** full-carrier nowhere-density plus generic fusion route derived on paper; Lean adapter pending.
**Scope:** for each b≥2 and σ∈[0,1], construct one compact perfect P⊂H(b,σ). The arbitrary uncountable analytic-subset version is not yet established.

## 1. Exact distinction

The binary subset-sum argument proves that for every nonzero finite polynomial P in enhanced readouts, its zero set has empty interior in the full admissible code space C(b,σ). The same holds for finite products of full code spaces.

It does NOT prove that the zero set has empty relative interior in every arbitrary compact perfect subset Q⊂C(b,σ). A perfect subset need not contain any full code cylinder. A closed nowhere-dense subset of the ambient code space can contain an entire perfect subset.

Therefore the earlier proposed implication
  full-code nowhere-density -> RCBlockNowhereDense on every perfect Q
is invalid.

In particular, the existing wrapper cs04_perfectFusion_native, whose input is RCBlockNowhereDense K F Q for an arbitrary supplied Cantor carrier Q, cannot be called from the full-code result alone.

## 2. Correct direct route

Use the lower-level generic fusion theorem already present in
  CS04_PERFECT_ALGEBRAIC_INDEPENDENCE/supplication_06/PerfectFusion.lean:
  cs04_countable_fusion.

It only requires:
  - a complete metric carrier X;
  - nonempty X;
  - every nonempty open subset of X to be nontrivial;
  - a countable sequence of closed nowhere-dense finite-arity relations
    R_n⊂X^(arity R_n).

Take X to be the full compact FRONTDOOR carrier H(b,σ), or equivalently
the compact admissible code space with the readout transported through
the code/readout homeomorphism.

The FRONTDOOR full carrier X=H(b,σ) is compact and perfect by its
existing topological theorem package. As a subtype of ℝ it is a
complete metric space. It is nonempty. The existing lemma
cs03_perfect_open_uncountable shows every nonempty relatively open
subset of X is uncountable, hence nontrivial. These are exactly the
carrier hypotheses required by cs04_countable_fusion.

For every finite arity n, finite enhanced-label set J, and nonzero
polynomial p over the countable field K in variables
  Fin n × EnhancedIndex,
define the relation
  Bad_p={(x₁,...,x_n)∈X^n:
           p((V_i(x_j))_(j,i))=0}.

The full-product binary-unisolvence theorem gives empty interior of
Bad_p. Coordinate continuity gives closedness. Hence Bad_p is a
closed nowhere-dense relation on X.

There are countably many finite arities, finite label supports and
polynomials over K. Enumerate them as R:ℕ→RCClosedRelation X.

Apply cs04_countable_fusion to obtain a continuous injection
  g:(ℕ→Bool)→X
such that for every scheduled relation R_k and every injective tuple
of branches, the corresponding tuple of image points avoids R_k.bad.

Let P=range(g). The existing Cantor-image construction supplies a
compact perfect subset of X. The avoidance property gives joint
algebraic independence of
  {V_i(x):x∈P, i∈EnhancedIndex}
over K.

This proves the full-carrier existence target without requiring
nowhere-density on arbitrary perfect subcarriers.

## 3. Enhanced index countability

EnhancedIndex consists of
  (χ,k,m,q), with χ primitive, k≥1, m,q∈ℕ.

PrimitiveDirichletCharacter is countable in the existing source.
The remaining coordinates are countable. Therefore EnhancedIndex is
countable, and every finite-block polynomial relation family is
countable.

No recoding into DirichletLIndex is needed for this direct generic
fusion route. If reusing the existing DirichletLIndex polynomial
scheduler is convenient, an explicit Nat-pairing equivalence can be
used, but it is optional.

## 4. Corrected theorem

For every b≥2, σ∈[0,1], and countable subfield K⊂ℂ, the on-paper
target is:

  ∃ P⊂H(b,σ),
    IsCompact(P) ∧ Perfect(P) ∧ Cardinal.mk(P)=continuum
    ∧ AlgebraicIndependent K
        (fun (x,i) => V_i(x)) indexed by P×EnhancedIndex.

This is conditional only on the exact CS08 coefficient-row theorem,
binary unisolvence, continuity, and the generic fusion implementation.

It is a new full-carrier theorem. It does not claim that every
uncountable analytic S⊂H(b,σ) contains such a P.

## 5. Stronger arbitrary-analytic-subset target

To recover the original CS04 quantifier
  ∀ uncountable analytic S⊂H(b,σ), ∃ perfect P⊂S ...
one needs a stronger provider. Sufficient options include:

A. Countable enhanced polynomial fibers:
   for every nonzero finite polynomial p, the set
   {x∈H : p(V_i(x))=0} is countable.
   Then every nonempty relatively open patch of every perfect Q
   contains a point outside the fiber, and the existing CS03
   rectangle-independence induction can be adapted.

B. Relative nondegeneracy:
   prove directly that every nonempty relatively open U⊂Q has
   enhanced-readout image not contained in any nonzero finite
   polynomial hypersurface, for every perfect Q under consideration.

Ambient nowhere-density alone is not enough for either conclusion.

## 6. Reuse map

The correct reusable part of CS04 is the generic relation-fusion core:
  cs04_countable_fusion,
  cs04_branch_limit,
  cs04_cantorCopy_range (or the corresponding Cantor-image theorem).

The wrapper cs04_perfectFusion_native is not directly reusable until
its stronger arbitrary-Q hypothesis is supplied.

A new CS08-specific relation scheduler over EnhancedIndex should feed
the same generic fusion core. This avoids duplicating the Cantor
construction while preserving the correct scope.

## 7. Evidence classification

BX-01: full-code finite enhanced coefficient nondegeneracy — on paper.
BX-02: full-code binary polynomial unisolvence — on paper.
BX-03: finite-product full-code nowhere-density — on paper.
BX-04: continuity of enhanced readouts — on paper.
BX-05: generic countable-relation fusion implication — existing prepared
       CS04 source, reused conditionally.
WX-01: Lean formalization of CS08 enhanced coefficient rows.
WX-02: Lean formalization of binary unisolvence and closed relation sets.
WX-03: EnhancedIndex polynomial schedule and generic-fusion adapter.
WX-04: native verification of CS08 and the reused CS04 dependency.
WX-05: arbitrary uncountable analytic-subset strengthening, if retained
       as a required target.

No P-admission, OZDI, or differential-algebraic independence over
C(s) is asserted. No Lean compilation or worker submission is claimed.
