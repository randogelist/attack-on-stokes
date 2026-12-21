# New.Heights

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## New.Heights.Heights

[Source](../../GRH/src/New/Heights/Heights.lean) · 70 lines in the indexed edition

```text
Heights of families indexed by ℓ-adic embeddings; product formula. A height bound is defined,
through one auxiliary nonzero number, for families of complex numbers indexed by the isomorphisms of
C with an algebraic closure of Q_ℓ; bounds add in products and any bound for the constant family 1
is nonnegative (product formula). The product formula through a
norm and adelic norms changed place by place are standard. Related work: Gaudron, Pentes des fibrés
vectoriels adéliques, 2006; Bombieri–Gubler, Heights in Diophantine Geometry, ch. 1, 2006; K.
Conrad, Zorn's lemma and some applications II, notes.

This file: Heights of families indexed by ℓ-adic embeddings: additivity and product formula.
```

**Imports**  [`Lib.CM.Genus.QuadraticZeta`](Lib.CM.md#libcmgenusquadraticzeta)

**Used by**  [`New.Selmer.FitTwists`](New.Selmer.md#newselmerfittwists), [`New.Heights.OneDeterminant`](New.Heights.md#newheightsonedeterminant)

## New.Heights.OneDeterminant

[Source](../../GRH/src/New/Heights/OneDeterminant.lean) · 137 lines in the indexed edition

```text
Few translates nearly span; height of one Gram determinant. If translates of a linear map spread
modulo every subspace, a logarithm times the least possible number of them nearly span the target,
and for a family completed to a basis the ratio of twisted to untwisted volume has height at most
the Gram size plus twice the index plus a cost per added vector. Greedy covering with a logarithmic
loss and size-versus-divisibility bounds for a determinant are known. Related work: Wolsey, Greedy
algorithm for the submodular set covering problem, 1982; Bost, Algebraic leaves of algebraic
foliations over number fields, 2001; Laurent, Linear forms in two logarithms and interpolation
determinants, 1994.

Part of: Second moment of the Poincaré series with constant one (see New.Filling.Moments).

This file: Positive-type functions avoid singular minors; Hilbert-Schmidt variance inequality giving
spread. Few translates nearly span; height bound for a ratio of Gram determinants.
```

**Imports**  [`New.Heights.Heights`](New.Heights.md#newheightsheights)

**Used by**  [`New.Filling.Moments`](New.Filling.md#newfillingmoments)
