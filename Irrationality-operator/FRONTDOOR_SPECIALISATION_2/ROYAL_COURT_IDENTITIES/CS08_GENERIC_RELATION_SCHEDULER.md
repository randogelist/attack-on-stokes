# CS08_GENERIC_RELATION_SCHEDULER

**Parent:** CS08_FULL_CARRIER_FUSION_CORRECTION
**Reuse:** CS04 cs04_countable_fusion and cs04_cantorCopy_range
**Status:** exact Lean-facing interface specified; source implementation pending.
**Scope:** full carrier H(b,σ), all 0≤σ≤1.

## 1. Enhanced index

Use
  EnhancedIndex = PrimitiveDirichletCharacter × {k:ℕ // 1≤k} × ℕ × ℕ.

It is countable because PrimitiveDirichletCharacter is countable and
finite products of countable types are countable.

No index recoding is needed. The generic polynomial scheduler can be
defined directly over EnhancedIndex.

## 2. Countable polynomial relation type

For fixed countable field K define
  CS08PolynomialRelation K :=
    Σ n:ℕ, {p : MvPolynomial (Fin (n+1) × EnhancedIndex) K // p≠0}.

For each n, the variable type Fin(n+1)×EnhancedIndex is countable.
MvPolynomial over a countable field and countable variable type is
countable because each polynomial has finite support. A countable
dependent sum of these types is countable.

The type is nonempty (arity one and polynomial 1), so there exists a
surjection
  schedule : ℕ → CS08PolynomialRelation K.

## 3. Evaluation and bad relations

Let X=H(b,σ). Define
  E_n : (Fin n → X) → ℂ
by
  E_n(t)=MvPolynomial.aeval
    (fun (j,i) => V_i(t j)) p.

For a scheduled relation r=(n,p), define
  R_r.bad={t : Fin(n+1)→X | E_(n+1)(t)=0}.

Coordinate continuity makes E_n continuous, hence R_r.bad closed.
The full-product binary-unisolvence theorem gives empty interior of
R_r.bad in X^(n+1).

Thus R_r is a valid RCClosedRelation X.

## 4. Feed the existing generic fusion core

Define R : ℕ → RCClosedRelation X by applying the scheduler and the
closed/empty-interior proofs.

The full carrier X is compact and perfect by the FRONTDOOR theorem
package. Therefore:
  - X is complete under its subspace metric;
  - X is nonempty;
  - every nonempty open subset is nontrivial.

Apply the existing theorem
  cs04_countable_fusion
with this X and R.

It returns a continuous injective
  g : (ℕ→Bool) → X
such that for every scheduled relation and every injective tuple of
branches, the image tuple avoids the relation.

Put P=range(g). The existing Cantor-image lemma
  cs04_cantorCopy_range
gives RCCantorCopy P, hence compactness, perfectness and cardinality
continuum.

## 5. Recover joint algebraic independence

Take a nonzero polynomial in finitely many variables indexed by
P×EnhancedIndex. Only finitely many parameter points occur. Enumerate
the distinct points as a finite tuple t : Fin n → P; injectivity holds
by distinctness.

Transfer the polynomial to a member of
  MvPolynomial (Fin n × EnhancedIndex) K
using the finite variable-renaming equivalence. Its scheduled relation
is avoided by the fusion property. Therefore the polynomial does not
vanish.

This proves
  AlgebraicIndependent K
    (fun z : P × EnhancedIndex => V_z.2(z.1))
for the entire enhanced family.

## 6. Public endpoint signature

The proposed public theorem is:

  CS08_FULL_CARRIER_PERFECT_INDEPENDENCE
    (K : Type) [Field K] [Algebra K ℂ] [Countable K]
    (b : ℕ) (σ : ℝ) (hb : 2≤b) (hs : 0≤σ) (ht : σ≤1) :
      ∃ P : Set ℝ,
        P ⊆ H b σ ∧
        RCCantorCopy P ∧
        AlgebraicIndependent K
          (fun z : P × EnhancedIndex => V_(z.2)(z.1))

The theorem is conditional on the prepared FRONTDOOR compact/perfect
carrier result and the CS08 analytical nowhere-density provider.

## 7. Exact boundary of this endpoint

This full-carrier theorem does not prove:
  ∀ uncountable analytic S⊂H(b,σ), ∃ such P⊂S.

For that stronger statement, the CS08 polynomial relation fibers must
be shown countable, or a suitable relative nondegeneracy theorem must
be proved on every perfect subcarrier. Ambient nowhere-density alone
does not suffice.

This endpoint also does not imply differential-algebraic independence
over ℂ(s), P-admission, or OZDI.

No Lean compilation, worker submission, or kernel verification is claimed.
