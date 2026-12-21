# Lib.GLn

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## Lib.GLn.SchurModule.Nabla

[Source](../../GRH/src/Lib/GLn/SchurModule/Nabla.lean) · 85 lines in the indexed edition

```text
Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character
(known result; see Lib.GLn.SchurModule.MinorBasis).

This file: Basic API: Borel semi-invariant polynomials, substitution, Fischer product, base
change.
```

**Imports**  [`Lib.General.Algebra.ZerosCostDegree`](Lib.General.md#libgeneralalgebrazeroscostdegree)

**Used by**  [`Lib.Weil.Fock.FockHarmonicCoeff`](Lib.Weil.md#libweilfockfockharmoniccoeff), [`Lib.GLn.SchurModule.Bordering`](Lib.GLn.md#libglnschurmodulebordering), [`Lib.DiscreteSeries.Theta.FischerDecomposition`](Lib.DiscreteSeries.md#libdiscreteseriesthetafischerdecomposition)

## Lib.GLn.SchurModule.Bordering

[Source](../../GRH/src/Lib/GLn/SchurModule/Bordering.lean) · 112 lines in the indexed edition

```text
Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character
(known result; see Lib.GLn.SchurModule.MinorBasis).

Part of: Weyl character and dimension formulas for U(n) and products of unitary groups (known
result; see Lib.DiscreteSeries.Character.KTypeMultiplicity).

This file: Leading terms in one row, bordering of minors, recursion for alternants.
```

**Imports**  [`Lib.GLn.SchurModule.Nabla`](Lib.GLn.md#libglnschurmodulenabla)

**Used by**  [`Lib.GLn.SchurModule.Interlacing`](Lib.GLn.md#libglnschurmoduleinterlacing)

## Lib.GLn.SchurModule.Interlacing

[Source](../../GRH/src/Lib/GLn/SchurModule/Interlacing.lean) · 59 lines in the indexed edition

```text
Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character
(known result; see Lib.GLn.SchurModule.MinorBasis).

This file: Leading exponent in a row interlaces; leading coefficient is again semi-invariant.
```

**Imports**  [`Lib.GLn.SchurModule.Bordering`](Lib.GLn.md#libglnschurmodulebordering)

**Used by**  [`Lib.GLn.SchurModule.MinorBasis`](Lib.GLn.md#libglnschurmoduleminorbasis)

## Lib.GLn.SchurModule.MinorBasis

[Source](../../GRH/src/Lib/GLn/SchurModule/MinorBasis.lean) · 51 lines in the indexed edition

```text
Known result: Standard basis theorem for Schur (dual Weyl) modules over any ring, with
character. The module here consists of the polynomials on matrices semi-invariant under a triangular
group, for several places at once. The basis is a set of products of minors built one row at a time,
not the semistandard tableaux, and its character is Weyl's quotient of alternants. Source: De
Concini, Eisenbud, Procesi, Young diagrams and determinantal varieties, Invent. Math. 56 (1980);
Akin, Buchsbaum, Weyman, Schur functors and Schur complexes, Adv. Math. 44 (1982), II.2.16, II.4.11.

This file: Products of minors form a basis over every ring, with character identity.
```

**Imports**  [`Lib.GLn.SchurModule.Interlacing`](Lib.GLn.md#libglnschurmoduleinterlacing)

**Used by**  [`Lib.GLn.SchurModule.SchurMatrix`](Lib.GLn.md#libglnschurmoduleschurmatrix)

## Lib.GLn.SchurModule.SchurMatrix

[Source](../../GRH/src/Lib/GLn/SchurModule/SchurMatrix.lean) · 176 lines in the indexed edition

```text
Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character
(known result; see Lib.GLn.SchurModule.MinorBasis).

This file: Universal basis, Schur matrices with functoriality and base change, Weyl character
formula.
```

**Imports**  [`Lib.GLn.SchurModule.MinorBasis`](Lib.GLn.md#libglnschurmoduleminorbasis)

**Used by**  [`Lib.GLn.SchurModule.RationalRep`](Lib.GLn.md#libglnschurmodulerationalrep)

## Lib.GLn.SchurModule.RationalRep

[Source](../../GRH/src/Lib/GLn/SchurModule/RationalRep.lean) · 9 lines in the indexed edition

```text
Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character
(known result; see Lib.GLn.SchurModule.MinorBasis).

This file: Rational representation of a product of GL_n on Weyl's lattice, twisted by
determinants.
```

**Imports**  [`Lib.GLn.SchurModule.SchurMatrix`](Lib.GLn.md#libglnschurmoduleschurmatrix)

**Used by**  [`Lib.Weil.Construction.DataProduct`](Lib.Weil.md#libweilconstructiondataproduct), [`Lib.GLn.SchurModule.Hook`](Lib.GLn.md#libglnschurmodulehook)

## Lib.GLn.SchurModule.Hook

[Source](../../GRH/src/Lib/GLn/SchurModule/Hook.lean) · 115 lines in the indexed edition

```text
Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character
(known result; see Lib.GLn.SchurModule.MinorBasis).

This file: Weights majorised by λ, extremal weights have multiplicity one, symmetric power case.
Positivity and crude bound for Fischer norms of products of minors.
```

**Imports**  [`Lib.GLn.SchurModule.RationalRep`](Lib.GLn.md#libglnschurmodulerationalrep)

**Used by**  [`Lib.GLn.SchurModule.Gram`](Lib.GLn.md#libglnschurmodulegram)

## Lib.GLn.SchurModule.Gram

[Source](../../GRH/src/Lib/GLn/SchurModule/Gram.lean) · 181 lines in the indexed edition

```text
Part of: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n) (known
result; see Lib.Adelic.CuspForms.DeltaForms).

This file: Contravariant form on Weyl's lattice: symmetric, positive, invariant, inverse to the
Fischer product up to the hook number.
```

**Imports**  [`Lib.GLn.SchurModule.Hook`](Lib.GLn.md#libglnschurmodulehook)

**Used by**  [`Lib.GLn.Branching.BranchingVector`](Lib.GLn.md#libglnbranchingbranchingvector)

## Lib.GLn.Branching.BranchingVector

[Source](../../GRH/src/Lib/GLn/Branching/BranchingVector.lean) · 193 lines in the indexed edition

```text
Part of: Branching from GL(n+1) to GL(n) with multiplicity one (known result; see
Lib.GLn.Branching.Branching).

Part of: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n) (known
result; see Lib.Adelic.CuspForms.DeltaForms).

This file: Norm on Weyl's lattice, Zariski density of U(n), hook number clears denominators. Cartan
multiplication: integral, isometric, equivariant, split; submultiplicativity of norms. Denominator
of the branching vector bounded by the columns of height at least q.
```

**Imports**  [`Lib.General.LinearAlgebra.SubmersionZero`](Lib.General.md#libgenerallinearalgebrasubmersionzero), [`Lib.Adelic.Witt.FrameAction`](Lib.Adelic.md#libadelicwittframeaction), [`Lib.GLn.SchurModule.Gram`](Lib.GLn.md#libglnschurmodulegram)

**Used by**  [`Lib.Adelic.CuspForms.DeltaForms`](Lib.Adelic.md#libadeliccuspformsdeltaforms), [`Lib.GLn.Branching.Branching`](Lib.GLn.md#libglnbranchingbranching)

## Lib.GLn.Branching.Branching

[Source](../../GRH/src/Lib/GLn/Branching/Branching.lean) · 261 lines in the indexed edition

```text
Known result: Branching from GL(n+1) to GL(n) with multiplicity one. For one interlacing pair,
this file gives an integer matrix with an explicit norm bound, equivariant over every field of
characteristic 0, of which every unitarily equivariant map is a multiple. The matrix is shown to be
non-zero only inside the proof. Source: Goodman, Wallach 2009, Theorem 8.1.1; Zhelobenko, Compact
Lie Groups and their Representations, 1973, ch. X; Molev, Gelfand-Tsetlin bases for classical Lie
algebras, arXiv math/0211289.

Known result: Dual of a Weyl module by Jacobi's complementary minors, and the Cartan component. The
groups here are products of GL_n, and the duality and the Cartan map are integer matrices, isometric
and equivariant over fields of characteristic 0. The duality has an integral inverse, and the Cartan
map has an integral left inverse. Source: Fulton, Harris, Representation Theory, 1991, section 15.5;
Jantzen 2003; for Jacobi's identity, Grinberg, An Introduction to Algebraic Combinatorics, Thm
6.4.48.

This file: Extremal vector is cyclic; Schur's lemma for U(n) on Weyl modules. Dual of a Weyl module
by Jacobi complementary minors, as unimodular integral isometry. Multiplicity-one branching GL(n+1)
to GL(n) as an integral map with explicit norm bound.
```

**Imports**  [`Lib.GLn.Branching.BranchingVector`](Lib.GLn.md#libglnbranchingbranchingvector), [`Lib.General.LinearAlgebra.ExpSurjective`](Lib.General.md#libgenerallinearalgebraexpsurjective)

**Used by**  [`Lib.GLn.Dual.MixedCartan`](Lib.GLn.md#libglndualmixedcartan), [`Lib.GLn.SchurModule.SchurContinuous`](Lib.GLn.md#libglnschurmoduleschurcontinuous)

## Lib.GLn.Dual.MixedCartan

[Source](../../GRH/src/Lib/GLn/Dual/MixedCartan.lean) · 44 lines in the indexed edition

```text
Part of: Dual of a Weyl module by Jacobi's complementary minors; Cartan component (known result;
see Lib.GLn.Branching.Branching).

This file: Integral isometric Cartan component of a Weyl module tensor a dual Weyl module.
```

**Imports**  [`Lib.Adelic.CuspForms.DeltaForms`](Lib.Adelic.md#libadeliccuspformsdeltaforms), [`Lib.GLn.Branching.Branching`](Lib.GLn.md#libglnbranchingbranching)

**Used by**  [`Lib.GLn.Dual.ClassSum`](Lib.GLn.md#libglndualclasssum)

## Lib.GLn.Dual.ClassSum

[Source](../../GRH/src/Lib/GLn/Dual/ClassSum.lean) · 105 lines in the indexed edition

```text
Part of: Dual of a Weyl module by Jacobi's complementary minors; Cartan component (known result;
see Lib.GLn.Branching.Branching).

Part of: Abstract Hecke operators of a pair (G,K), level eigenspaces, weighted class sums (known
result; see Lib.Adelic.Hecke.ClassMean).

This file: Tensors on complementary blocks lie in the Cartan component; integral, isometric,
equivariant product. Linearity, Fubini and integrality of class sums weighted by automorphism
groups.
```

**Imports**  [`Lib.GLn.Dual.MixedCartan`](Lib.GLn.md#libglndualmixedcartan), [`Lib.General.LinearAlgebra.BlockMatrices`](Lib.General.md#libgenerallinearalgebrablockmatrices)

**Used by**  [`Lib.Adelic.CuspForms.LevelForms`](Lib.Adelic.md#libadeliccuspformslevelforms)

## Lib.GLn.SchurModule.WeightRepBasic

[Source](../../GRH/src/Lib/GLn/SchurModule/WeightRepBasic.lean) · 119 lines in the indexed edition

```text
Part of: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n) (known
result; see Lib.Adelic.CuspForms.DeltaForms).

This file: Unitary groups acting on Weyl modules, invariant metric, extremal vector, Harish-Chandra
parameter. Algebraic modular forms on the standard definite unitary group; p-adic gauge. Weight
representation: base change, integrality, unitary invariance of the contravariant form.
```

**Imports**  [`Lib.Adelic.CuspForms.DeltaForms`](Lib.Adelic.md#libadeliccuspformsdeltaforms), [`Lib.ClassField.Places.UnramifiedCharacters`](Lib.ClassField.md#libclassfieldplacesunramifiedcharacters), [`Lib.Adelic.Adeles.RationalPoints`](Lib.Adelic.md#libadelicadelesrationalpoints)

**Used by**  [`Lib.Adelic.CuspForms.ClassReps`](Lib.Adelic.md#libadeliccuspformsclassreps), [`Lib.Adelic.CuspForms.SmoothFormPairing`](Lib.Adelic.md#libadeliccuspformssmoothformpairing), [`Lib.GLn.SchurModule.SchurOrthogonality`](Lib.GLn.md#libglnschurmoduleschurorthogonality)

## Lib.GLn.SchurModule.SchurContinuous

[Source](../../GRH/src/Lib/GLn/SchurModule/SchurContinuous.lean) · 10 lines in the indexed edition

```text
Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character
(known result; see Lib.GLn.SchurModule.MinorBasis).

This file: Continuity of the Schur matrix in its argument.
```

**Imports**  [`Lib.GLn.Branching.Branching`](Lib.GLn.md#libglnbranchingbranching)

**Used by**  [`Lib.GLn.SchurModule.SchurOrthogonality`](Lib.GLn.md#libglnschurmoduleschurorthogonality)

## Lib.GLn.SchurModule.SchurOrthogonality

[Source](../../GRH/src/Lib/GLn/SchurModule/SchurOrthogonality.lean) · 98 lines in the indexed edition

```text
Lemmas on Weyl representations, their Gram form and the highest vector, used to turn algebraic
forms into functions on G.

Part of: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n) (known
result; see Lib.Adelic.CuspForms.DeltaForms).

Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms (known
result; see Lib.Adelic.CuspForms.Petersson).

This file: Maps between algebraic forms and scalar functions on the adelic group. Schur
orthogonality on products of U(n); highest coefficient as product of principal minors.
```

**Imports**  [`Lib.GLn.SchurModule.WeightRepBasic`](Lib.GLn.md#libglnschurmoduleweightrepbasic), [`Lib.GLn.SchurModule.SchurContinuous`](Lib.GLn.md#libglnschurmoduleschurcontinuous), [`Lib.Weil.Construction.DataProduct`](Lib.Weil.md#libweilconstructiondataproduct), [`Lib.DiscreteSeries.Theta.LocalThetaCorrespondence`](Lib.DiscreteSeries.md#libdiscreteseriesthetalocalthetacorrespondence)

**Used by**  [`Lib.Adelic.CuspForms.WeightParameter`](Lib.Adelic.md#libadeliccuspformsweightparameter), [`Lib.DiscreteSeries.Character.KTypeMultiplicity`](Lib.DiscreteSeries.md#libdiscreteseriescharacterktypemultiplicity), [`Lib.Adelic.CuspForms.FormRepresentation`](Lib.Adelic.md#libadeliccuspformsformrepresentation)

## Lib.GLn.Dual.DualWeights

[Source](../../GRH/src/Lib/GLn/Dual/DualWeights.lean) · 37 lines in the indexed edition

```text
Part of: Dual of a Weyl module by Jacobi's complementary minors; Cartan component (known result;
see Lib.GLn.Branching.Branching).

This file: Integral invariant pairing of opposite weights; it gives the values of `ofAlgForm`.
```

**Imports**  [`Lib.Weil.CompactLift.RallisFormula`](Lib.Weil.md#libweilcompactliftrallisformula), [`Lib.Cohomology.Etale.TestRings`](Lib.Cohomology.md#libcohomologyetaletestrings)

**Used by**  [`New.Seesaw.PairTensorData`](New.Seesaw.md#newseesawpairtensordata)
