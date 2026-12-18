# CS08_GENERIC_FINITE_BLOCK_AVOIDANCE_LEMMA

**Parent:** CS08_GENERIC_RELATION_SCHEDULER
**Purpose:** close the last logical step from scheduled relation avoidance to algebraic independence.
**Status:** exact generic proof architecture derived; Lean adapter pending.

## 1. Generic statement

Let K be a field embedded in ℂ, let I be a countable type, let X be a
set/carrier, and let F : X → I → ℂ.

Assume there is a continuous injection
  g : (ℕ → Bool) → X
such that for every n≥1 and every nonzero polynomial
  p : MvPolynomial (Fin n × I) K,
and every injective tuple of branches
  x : Fin n → (ℕ → Bool),
the evaluation of p at the tuple
  (g(x j), i) ↦ F(g(x j),i)
is nonzero.

Then the family
  H : X × I → ℂ, H(x,i)=F(x,i),
restricted to P×I where P=range(g), is algebraically independent
over K.

This implication is purely algebraic. It does not use any further
analytic property of F.

## 2. Finite support reduction

Take a nonzero polynomial
  p : MvPolynomial (P × I) K
and suppose, for contradiction, that its evaluation under H vanishes.

The support of p is finite. Project its finite variable support to P:
  A₀ := (p.vars.image Prod.fst).

If A₀ is empty, p is a nonzero constant, whose evaluation cannot be
zero because K embeds into ℂ.

Otherwise enumerate the finite set A₀ by an equivalence
  e : A₀ ≃ Fin |A₀|.
Let
  t : Fin |A₀| → P
be the corresponding injective tuple.

Use the product embedding
  v : Fin |A₀| × I → P × I,
  v(j,i)=(t(j),i).

The support of p lies in the range of v. The standard
MvPolynomial variable-renaming theorem therefore gives a polynomial
  q : MvPolynomial (Fin |A₀| × I) K
such that
  p = q.rename v
and q≠0, since renaming along an injective map is injective.

The assumed vanishing of p becomes the vanishing of q evaluated on
the tuple t. This contradicts the scheduled relation-avoidance
property for the corresponding finite polynomial q.

Thus no nonzero polynomial over K vanishes on H restricted to P×I,
which is precisely algebraic independence.

## 3. Scheduling

The relation type is
  CS08PolynomialRelation K :=
    Σ n : ℕ, {p : MvPolynomial (Fin (n+1) × I) K // p≠0}.

If K and I are countable, then every variable type Fin(n+1)×I is
countable. A multivariate polynomial has finite support, so
MvPolynomial (Fin(n+1)×I) K is countable. The dependent sum over n
is countable and nonempty. Hence choose a surjection
  schedule : ℕ → CS08PolynomialRelation K.

For r=(n,p), define the closed relation
  bad_r = {t : Fin(n+1)→X | eval(p,t)=0}.

If the readout coordinates are continuous, bad_r is closed. If the
full-product binary unisolvence argument proves empty interior, bad_r
is nowhere dense. Thus bad_r forms an RCClosedRelation X.

Applying cs04_countable_fusion to this schedule gives the branch
injection and avoidance hypothesis of §1.

## 4. No need for the DirichletLIndex-specific recovery theorem

The existing cs04_independent_of_finite_block_avoidance is specialized
to DirichletLIndex and RC polynomial names. It should not be called
directly for CS08Index.

Instead, copy its finite-support/rename argument with the generic
countable type I. The proof uses only:
  - finite support of MvPolynomial;
  - a finite enumeration of parameter points;
  - injectivity of the Cantor map;
  - injectivity of MvPolynomial.rename along an embedding.

No Dirichlet arithmetic is used in this last step.

## 5. Evidence boundary

This closes the logical architecture between generic fusion avoidance
and algebraic independence. It does not establish the analytic
nowhere-density provider, coordinate continuity, or native elaboration.

The remaining Lean adapter is finite-support bookkeeping and generic
MvPolynomial renaming. It is not a new analytical condition.

No Lean compilation, worker submission, or kernel verification is claimed.
