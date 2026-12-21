# Lib.Cohomology

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## Lib.Cohomology.Etale.Defs

[Source](../../GRH/src/Lib/Cohomology/Etale/Defs.lean) · 205 lines in the indexed edition

```text
Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Cohomology as Ext of presheaves: equivalences, dense subfunctors, comparisons, fibre
powers, additivity.
```

**Imports**  [`Lib.General.LinearAlgebra.Base`](Lib.General.md#libgenerallinearalgebrabase)

**Used by**  [`Lib.Cohomology.Etale.TestCohomology`](Lib.Cohomology.md#libcohomologyetaletestcohomology), [`Lib.Cohomology.Etale.Functoriality`](Lib.Cohomology.md#libcohomologyetalefunctoriality)

## Lib.Cohomology.Etale.TestCohomology

[Source](../../GRH/src/Lib/Cohomology/Etale/TestCohomology.lean) · 81 lines in the indexed edition

```text
Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Test rings, functors of points, locally constant coefficients, cohomology as Ext.
```

**Imports**  [`Lib.Cohomology.Etale.Defs`](Lib.Cohomology.md#libcohomologyetaledefs), [`Lib.General.Algebra.AdicRingHomExt`](Lib.General.md#libgeneralalgebraadicringhomext)

**Used by**  [`Lib.Cohomology.Etale.TestRings`](Lib.Cohomology.md#libcohomologyetaletestrings)

## Lib.Cohomology.Etale.TestRings

[Source](../../GRH/src/Lib/Cohomology/Etale/TestRings.lean) · 75 lines in the indexed edition

```text
Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Test rings: products, quotients, localisations; local rings are valuation rings of
algebraically closed fields.
```

**Imports**  [`Lib.Cohomology.Etale.TestCohomology`](Lib.Cohomology.md#libcohomologyetaletestcohomology)

**Used by**  [`Lib.Adelic.Hecke.ClassSumBounds`](Lib.Adelic.md#libadelicheckeclasssumbounds), [`New.Curve.ConjugatesOfJets`](New.Curve.md#newcurveconjugatesofjets), [`Lib.GLn.Dual.DualWeights`](Lib.GLn.md#libglndualdualweights), [`Lib.Shimura.ThetaGroup.SectionLifts`](Lib.Shimura.md#libshimurathetagroupsectionlifts), [`Lib.General.Algebra.MultivariateHensel`](Lib.General.md#libgeneralalgebramultivariatehensel), [`Lib.Cohomology.Etale.TestEnvelope`](Lib.Cohomology.md#libcohomologyetaletestenvelope), [`Lib.Weil.Fock.ReproducingFormula`](Lib.Weil.md#libweilfockreproducingformula)

## Lib.Cohomology.Etale.Functoriality

[Source](../../GRH/src/Lib/Cohomology/Etale/Functoriality.lean) · 102 lines in the indexed edition

```text
Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Functoriality of Ext of abelian presheaves in both variables and along exact functors.
```

**Imports**  [`Lib.Cohomology.Etale.Defs`](Lib.Cohomology.md#libcohomologyetaledefs)

**Used by**  [`Lib.General.Geometry.LocalTerms`](Lib.General.md#libgeneralgeometrylocalterms), [`Lib.Cohomology.Hodge.WitnessCocycles`](Lib.Cohomology.md#libcohomologyhodgewitnesscocycles)

## Lib.Cohomology.Hodge.WitnessCocycles

[Source](../../GRH/src/Lib/Cohomology/Hodge/WitnessCocycles.lean) · 184 lines in the indexed edition

```text
Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).
```

**Imports**  [`Lib.Cohomology.Etale.Functoriality`](Lib.Cohomology.md#libcohomologyetalefunctoriality)

**Used by**  [`Lib.General.Algebra.CechDescent`](Lib.General.md#libgeneralalgebracechdescent)

## Lib.Cohomology.Etale.BijectiveComparisons

[Source](../../GRH/src/Lib/Cohomology/Etale/BijectiveComparisons.lean) · 213 lines in the indexed edition

```text
Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Covers by sums of representables; Ext commutes with products of coefficient functors. A
pointwise bijection of functors induces isomorphisms on cohomology. Bijectivity criteria for
comparison maps: representables, Čech descent, fibrewise and universal points.
```

**Imports**  [`Lib.General.Algebra.DisjointUnions`](Lib.General.md#libgeneralalgebradisjointunions)

**Used by**  [`Lib.Cohomology.Hodge.CupProduct`](Lib.Cohomology.md#libcohomologyhodgecupproduct), [`Lib.Cohomology.Etale.Partitions`](Lib.Cohomology.md#libcohomologyetalepartitions), [`Lib.General.Algebra.TensorCohomology`](Lib.General.md#libgeneralalgebratensorcohomology), [`Lib.Cohomology.Etale.AcyclicTests`](Lib.Cohomology.md#libcohomologyetaleacyclictests)

## Lib.Cohomology.Hodge.CupProduct

[Source](../../GRH/src/Lib/Cohomology/Hodge/CupProduct.lean) · 249 lines in the indexed edition

```text
Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).

This file: Tensor product of functors, total Ext with Yoneda composition, cup product and
naturality.
```

**Imports**  [`Lib.Cohomology.Etale.BijectiveComparisons`](Lib.Cohomology.md#libcohomologyetalebijectivecomparisons)

**Used by**  [`Lib.Cohomology.Etale.RelativeChains`](Lib.Cohomology.md#libcohomologyetalerelativechains), [`Lib.General.Geometry.OpenSubfunctors`](Lib.General.md#libgeneralgeometryopensubfunctors)

## Lib.Cohomology.Etale.Partitions

[Source](../../GRH/src/Lib/Cohomology/Etale/Partitions.lean) · 148 lines in the indexed edition

```text
Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Dense subfunctors form a Grothendieck topology; Mayer–Vietoris short exact sequence.
Composition of pull-backs; an equivalence can be checked over a dense subfunctor. Idempotent
partitions and Zariski-local subfunctors are dense for additive coefficients on comparable rings.
```

**Imports**  [`Lib.General.Geometry.LocalTerms`](Lib.General.md#libgeneralgeometrylocalterms), [`Lib.Cohomology.Etale.BijectiveComparisons`](Lib.Cohomology.md#libcohomologyetalebijectivecomparisons)

**Used by**  [`Lib.Cohomology.Etale.Relations`](Lib.Cohomology.md#libcohomologyetalerelations), [`Lib.Cohomology.Etale.ClosedClasses`](Lib.Cohomology.md#libcohomologyetaleclosedclasses), [`Lib.Cohomology.Etale.ContinuityAtlas`](Lib.Cohomology.md#libcohomologyetalecontinuityatlas)

## Lib.Cohomology.Etale.Relations

[Source](../../GRH/src/Lib/Cohomology/Etale/Relations.lean) · 20 lines in the indexed edition

```text
Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: A relation among maps on a locus with the same cohomology gives a relation among
pull-backs.
```

**Imports**  [`Lib.Cohomology.Etale.Partitions`](Lib.Cohomology.md#libcohomologyetalepartitions)

**Used by**  [`Lib.Cohomology.Etale.RelativeChains`](Lib.Cohomology.md#libcohomologyetalerelativechains)

## Lib.Cohomology.Etale.RelativeChains

[Source](../../GRH/src/Lib/Cohomology/Etale/RelativeChains.lean) · 133 lines in the indexed edition

```text
Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Relative cohomology of pairs of functors; locally zero sections, excision, transfer.
```

**Imports**  [`Lib.Cohomology.Hodge.CupProduct`](Lib.Cohomology.md#libcohomologyhodgecupproduct), [`Lib.Cohomology.Etale.Relations`](Lib.Cohomology.md#libcohomologyetalerelations)

**Used by**  [`Lib.PadicComparison.Descent.VDescent`](Lib.PadicComparison.md#libpadiccomparisondescentvdescent), [`Lib.Cohomology.Etale.GluingWithSupports`](Lib.Cohomology.md#libcohomologyetalegluingwithsupports)

## Lib.Cohomology.Etale.ClosedClasses

[Source](../../GRH/src/Lib/Cohomology/Etale/ClosedClasses.lean) · 28 lines in the indexed edition

```text
Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Closed classes of functors: stable under bijections, finite unions and exact functors.
```

**Imports**  [`Lib.Cohomology.Etale.Partitions`](Lib.Cohomology.md#libcohomologyetalepartitions)

**Used by**  [`Lib.General.Geometry.OpenSubfunctors`](Lib.General.md#libgeneralgeometryopensubfunctors)

## Lib.Cohomology.Etale.TestEnvelope

[Source](../../GRH/src/Lib/Cohomology/Etale/TestEnvelope.lean) · 59 lines in the indexed edition

```text
Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Functorial envelope: maps from given rings to tests factor through a test ring.
```

**Imports**  [`Lib.Cohomology.Etale.TestRings`](Lib.Cohomology.md#libcohomologyetaletestrings)

**Used by**  [`Lib.Cohomology.Etale.AcyclicTests`](Lib.Cohomology.md#libcohomologyetaleacyclictests)

## Lib.Cohomology.Etale.FilteredColimits

[Source](../../GRH/src/Lib/Cohomology/Etale/FilteredColimits.lean) · 65 lines in the indexed edition

```text
Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Commutation of cohomology with filtered limits descends along Čech covers.
```

**Imports**  [`Lib.General.Algebra.CechDescent`](Lib.General.md#libgeneralalgebracechdescent)

**Used by**  [`Lib.Cohomology.Etale.AcyclicTests`](Lib.Cohomology.md#libcohomologyetaleacyclictests)

## Lib.Cohomology.Etale.AcyclicTests

[Source](../../GRH/src/Lib/Cohomology/Etale/AcyclicTests.lean) · 117 lines in the indexed edition

```text
Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

Part of: Proper base change; invariance under extension of algebraically closed fields (known
result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).

This file: Relatively representable (affine) maps of functors on rings: pullbacks, closed and open
loci. Tests are acyclic; tests and locally constant functions commute with filtered colimits.
```

**Imports**  [`Lib.Cohomology.Etale.TestEnvelope`](Lib.Cohomology.md#libcohomologyetaletestenvelope), [`Lib.Cohomology.Etale.FilteredColimits`](Lib.Cohomology.md#libcohomologyetalefilteredcolimits), [`Lib.Cohomology.Etale.BijectiveComparisons`](Lib.Cohomology.md#libcohomologyetalebijectivecomparisons)

**Used by**  [`Lib.Cohomology.Etale.ContinuityAtlas`](Lib.Cohomology.md#libcohomologyetalecontinuityatlas)

## Lib.Cohomology.Etale.ContinuityAtlas

[Source](../../GRH/src/Lib/Cohomology/Etale/ContinuityAtlas.lean) · 111 lines in the indexed edition

```text
Known result: Descent of torsion étale cohomology along v-covers, with excision, transfer and
limits. Here cohomology is defined as Ext of presheaves on rings whose local rings are valuation
rings of algebraically closed fields. Descent, excision, transfer and limits are proved from this
definition, and equality with étale cohomology is neither proved nor used. Source: Scholze,
Berkovich Motives, arXiv 2412.03382 (2024), Thm 4.1 and Lemmas 4.7, 4.8 (descent and limits from
finitary functors on test rings); Bhatt, Mathew, The arc-topology, Duke Math. J. 170 (2021), Prop
5.2, Thm 5.4; Stacks project, Tag 09YQ; Scholze, Étale cohomology of diamonds, 7.15-7.16.

This file: Cohomology turns filtered limits of relatively affine functors into colimits; base change
functors.
```

**Imports**  [`Lib.Cohomology.Etale.AcyclicTests`](Lib.Cohomology.md#libcohomologyetaleacyclictests), [`Lib.Cohomology.Etale.Partitions`](Lib.Cohomology.md#libcohomologyetalepartitions)

**Used by**  [`Lib.Cohomology.Etale.ConnectedComponents`](Lib.Cohomology.md#libcohomologyetaleconnectedcomponents)

## Lib.Cohomology.Etale.ConnectedComponents

[Source](../../GRH/src/Lib/Cohomology/Etale/ConnectedComponents.lean) · 187 lines in the indexed edition

```text
Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

Part of: Tilting and untilting for products of perfectoid valuation rings over O_C (known result;
see Lib.Cohomology.ProperBaseChange.ValuativeDensity).

This file: Locally constant functions on tests are additive for idempotent partitions. Tilts of
products of valuation rings; kernel of theta is (xi); untilting isomorphism. Cohomological
equivalence can be checked on connected components, by Zorn's lemma.
```

**Imports**  [`Lib.General.Algebra.TensorCohomology`](Lib.General.md#libgeneralalgebratensorcohomology), [`Lib.Cohomology.Etale.ContinuityAtlas`](Lib.Cohomology.md#libcohomologyetalecontinuityatlas)

**Used by**  [`Lib.Cohomology.ProperBaseChange.ValuativeDensity`](Lib.Cohomology.md#libcohomologyproperbasechangevaluativedensity), [`Lib.Cohomology.Duality.Contraction`](Lib.Cohomology.md#libcohomologydualitycontraction)

## Lib.Cohomology.ProperBaseChange.ValuativeDensity

[Source](../../GRH/src/Lib/Cohomology/ProperBaseChange/ValuativeDensity.lean) · 532 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

Known result: Tilting and untilting for products of perfectoid valuation rings over O_C. Only
products of p-complete absolutely integrally closed valuation rings over O_C are treated here. Such
a ring is recovered from the Witt vectors of its tilt, tilting is fully faithful, and maps from a
perfect algebra to the tilt are maps from its untilt. Source: B. Bhatt, M. Morrow, P. Scholze,
Integral p-adic Hodge theory, Publ. Math. IHES 128 (2018), Lemma 3.10; P. Scholze, Perfectoid
spaces, Publ. Math. IHES 116 (2012), Theorem 5.2.

Part of: Proper base change; invariance under extension of algebraically closed fields (known
result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).

Part of: Almost acyclicity of the structure sheaf for the v-topology (known result; see
Lib.PadicComparison.Descent.AlmostAcyclic).

Part of: Faltings' toric towers and their Koszul complexes (known result; see
Lib.PadicComparison.ToricTower.CrystallineLines).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Proper functors and the Riemann-Zariski type space of places covering them. Homotopy
quotient by one endomorphism: Wang sequence and criterion via gamma minus one. Maps from perfect b
to the tilt equal maps from O_C tensor W(b). Perfect algebras, perfection, and the two-chart exact
sequence forcing f|g or g|f. A_inf-structures on tilted algebras; tensor with W(b) has no p-torsion.
Coefficients tensored with the maximal ideal of the tilt; the ideal is idempotent. Affine maps
surjective on valuation-ring points are covers: descent along v-covers.
```

**Imports**  [`Lib.Cohomology.Etale.ConnectedComponents`](Lib.Cohomology.md#libcohomologyetaleconnectedcomponents)

**Used by**  [`Lib.PadicComparison.Descent.TestCover`](Lib.PadicComparison.md#libpadiccomparisondescenttestcover), [`Lib.PadicComparison.Completion.RootSystems`](Lib.PadicComparison.md#libpadiccomparisoncompletionrootsystems), [`Lib.Cohomology.Etale.ProperFunctors`](Lib.Cohomology.md#libcohomologyetaleproperfunctors)

## Lib.Cohomology.Etale.GluingWithSupports

[Source](../../GRH/src/Lib/Cohomology/Etale/GluingWithSupports.lean) · 51 lines in the indexed edition

```text
Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Compatible classes with supports glue when lower degrees vanish.
```

**Imports**  [`Lib.Cohomology.Etale.RelativeChains`](Lib.Cohomology.md#libcohomologyetalerelativechains), [`Lib.General.Geometry.OpenSubfunctors`](Lib.General.md#libgeneralgeometryopensubfunctors)

**Used by**  [`Lib.General.Geometry.EtaleCharts`](Lib.General.md#libgeneralgeometryetalecharts)

## Lib.Cohomology.Hodge.HodgeSite

[Source](../../GRH/src/Lib/Cohomology/Hodge/HodgeSite.lean) · 234 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck symbols)
(known result; see Lib.Cohomology.Hodge.FixedPointFormula).

This file: Ext classes of cocycles of functors; connecting classes commute up to sign. Hodge
cohomology as Ext on pairs (algebra, free module); scaling, base change, charts.
```

**Imports**  [`Lib.General.Geometry.EtaleCharts`](Lib.General.md#libgeneralgeometryetalecharts)

**Used by**  [`Lib.Cohomology.Duality.Contraction`](Lib.Cohomology.md#libcohomologydualitycontraction), [`Lib.General.Geometry.ProperAtlas`](Lib.General.md#libgeneralgeometryproperatlas)

## Lib.Cohomology.Duality.Contraction

[Source](../../GRH/src/Lib/Cohomology/Duality/Contraction.lean) · 510 lines in the indexed edition

```text
Known result: Cup product with a degree-two class and closed supports, for mod-ℓ cohomology as
Ext. Only the formal set-up is given here, for Ext on test rings, namely ℓ-torsion coefficient
theories with closed supports cut out by families of ideals, and a degree-two class between flat
functors tensored with every functor. No Chern class, Künneth formula, Gysin map or Poincaré duality
is stated here. Source: for the setting, Milne, Étale Cohomology, Ch. VI.

Known result: The Leray–Hirsch theorem in Ext form, stating that a local basis of cohomology classes
is a global basis. Here it takes an abstract form for Ext groups of functors and finitely many
classes. If the Leray–Hirsch map is bijective on every representable functor, it is bijective on
every functor. Source: Leray, Hirsch; Hatcher, Algebraic Topology, Thm 4D.1; SGA 5 VII (projective
bundle formula).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: A degree-two Ext class between flat functors tensors naturally with every functor.
Leray–Hirsch map on Ext groups: degree truncation, long exact ladders, local to global. Coefficient
theories on test rings, closed supports, pushforward from zero loci, slices. Semilinear contraction
on exterior algebras and its derivation rule.
```

**Imports**  [`Lib.Cohomology.Etale.ConnectedComponents`](Lib.Cohomology.md#libcohomologyetaleconnectedcomponents), [`Lib.Cohomology.Hodge.HodgeSite`](Lib.Cohomology.md#libcohomologyhodgehodgesite)

**Used by**  [`Lib.PadicComparison.HodgeTate.HodgeTatePairs`](Lib.PadicComparison.md#libpadiccomparisonhodgetatehodgetatepairs), [`Lib.Cohomology.ProjectiveLine.LineChernClass`](Lib.Cohomology.md#libcohomologyprojectivelinelinechernclass), [`Lib.Cohomology.Hodge.Kunneth`](Lib.Cohomology.md#libcohomologyhodgekunneth)

## Lib.Cohomology.ProjectiveLine.PerfectLine

[Source](../../GRH/src/Lib/Cohomology/ProjectiveLine/PerfectLine.lean) · 165 lines in the indexed edition

```text
Part of: Kummer sequence, Chern class of O(1), projective line formula (tilted O/p coefficients)
(known result; see Lib.Cohomology.ProjectiveLine.NormalizationPullback).

This file: Perfected projective line from two perfect discs: tilted cohomology relative to infinity
vanishes.
```

**Imports**  [`Lib.PadicComparison.Descent.AlmostAcyclic`](Lib.PadicComparison.md#libpadiccomparisondescentalmostacyclic), [`Lib.PadicComparison.HodgeTate.HodgeTatePairs`](Lib.PadicComparison.md#libpadiccomparisonhodgetatehodgetatepairs)

**Used by**  [`Lib.Cohomology.ProjectiveLine.NormalizationPullback`](Lib.Cohomology.md#libcohomologyprojectivelinenormalizationpullback)

## Lib.Cohomology.ProjectiveLine.LineChernClass

[Source](../../GRH/src/Lib/Cohomology/ProjectiveLine/LineChernClass.lean) · 345 lines in the indexed edition

```text
Part of: Kummer sequence, Chern class of O(1), projective line formula (tilted O/p coefficients)
(known result; see Lib.Cohomology.ProjectiveLine.NormalizationPullback).

This file: Kummer sequence, trivialised Tate twist, and its cup action on torsion coefficient
theories. Projective line as functor, cocycle of O(1), first Chern class and its cup operator.
```

**Imports**  [`Lib.Cohomology.Duality.Contraction`](Lib.Cohomology.md#libcohomologydualitycontraction)

**Used by**  [`Lib.PadicComparison.Duality.MovingKernel`](Lib.PadicComparison.md#libpadiccomparisondualitymovingkernel), [`Lib.Cohomology.ProperBaseChange.PointwiseTests`](Lib.Cohomology.md#libcohomologyproperbasechangepointwisetests)

## Lib.Cohomology.ProperBaseChange.KummerLine

[Source](../../GRH/src/Lib/Cohomology/ProperBaseChange/KummerLine.lean) · 158 lines in the indexed edition

```text
Part of: Proper base change; invariance under extension of algebraically closed fields (known
result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).

This file: Mayer-Vietoris for locally constant functions on two rings with a common localisation.
```

**Imports**  [`Lib.PadicComparison.Descent.ReductionModP`](Lib.PadicComparison.md#libpadiccomparisondescentreductionmodp)

**Used by**  [`Lib.Cohomology.ProperBaseChange.SubringSplitting`](Lib.Cohomology.md#libcohomologyproperbasechangesubringsplitting)

## Lib.Cohomology.ProperBaseChange.SubringSplitting

[Source](../../GRH/src/Lib/Cohomology/ProperBaseChange/SubringSplitting.lean) · 93 lines in the indexed edition

```text
Part of: Proper base change; invariance under extension of algebraically closed fields (known
result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).

This file: A non-valuation subring splits into two larger ones with exact Mayer-Vietoris
sequence.
```

**Imports**  [`Lib.Cohomology.ProperBaseChange.KummerLine`](Lib.Cohomology.md#libcohomologyproperbasechangekummerline)

**Used by**  [`Lib.Cohomology.ProperBaseChange.ProperBaseChange`](Lib.Cohomology.md#libcohomologyproperbasechangeproperbasechange)

## Lib.Cohomology.Etale.ProperFunctors

[Source](../../GRH/src/Lib/Cohomology/Etale/ProperFunctors.lean) · 75 lines in the indexed edition

```text
Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

Part of: Proper base change; invariance under extension of algebraically closed fields (known
result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).

This file: Proper functors: fibre products, base change, dense images, cover by the space of
places.
```

**Imports**  [`Lib.Cohomology.ProperBaseChange.ValuativeDensity`](Lib.Cohomology.md#libcohomologyproperbasechangevaluativedensity)

**Used by**  [`Lib.Cohomology.ProperBaseChange.ProperBaseChange`](Lib.Cohomology.md#libcohomologyproperbasechangeproperbasechange)

## Lib.Cohomology.ProperBaseChange.ProperBaseChange

[Source](../../GRH/src/Lib/Cohomology/ProperBaseChange/ProperBaseChange.lean) · 112 lines in the indexed edition

```text
Known result: Proper base change and invariance under extension of algebraically closed fields.
Here the coefficients are constant F_ℓ, the base is an absolutely integrally closed valuation ring,
and properness of a functor is expressed by valuative lifting. The proof reduces to spaces of places
of a field, then uses Zorn's lemma on subrings with a Mayer–Vietoris splitting and Kummer theory.
Source: Artin, SGA 4 Exp. XII 5.1, 5.4, 5.5 (1973); Stacks Project Tag 095S; reduction to spaces of
places as in Scholze, Étale cohomology of diamonds (2017), Thm 19.2 and Lemma 19.4, after Huber,
Math. Ann. 295 (1993).

This file: Proper base change: closed fibre over an absolutely integrally closed valuation ring, F_l
coefficients.
```

**Imports**  [`Lib.Cohomology.ProperBaseChange.SubringSplitting`](Lib.Cohomology.md#libcohomologyproperbasechangesubringsplitting), [`Lib.Cohomology.Etale.ProperFunctors`](Lib.Cohomology.md#libcohomologyetaleproperfunctors)

**Used by**  [`Lib.General.Geometry.ProperSchemes`](Lib.General.md#libgeneralgeometryproperschemes)

## Lib.Cohomology.ProperBaseChange.FieldExtension

[Source](../../GRH/src/Lib/Cohomology/ProperBaseChange/FieldExtension.lean) · 90 lines in the indexed edition

```text
Part of: Proper base change; invariance under extension of algebraically closed fields (known
result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).

This file: Cohomology invariant under algebraically closed field extension; classes detected at
points.
```

**Imports**  [`Lib.General.Geometry.ProperSchemes`](Lib.General.md#libgeneralgeometryproperschemes)

**Used by**  [`Lib.Cohomology.ProperBaseChange.PointwiseTests`](Lib.Cohomology.md#libcohomologyproperbasechangepointwisetests)

## Lib.Cohomology.ProperBaseChange.PointwiseTests

[Source](../../GRH/src/Lib/Cohomology/ProperBaseChange/PointwiseTests.lean) · 91 lines in the indexed edition

```text
Part of: Proper base change; invariance under extension of algebraically closed fields (known
result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).

This file: Proper base change with supports: classes detected on geometric points, field-extension
invariance.
```

**Imports**  [`Lib.Cohomology.ProjectiveLine.LineChernClass`](Lib.Cohomology.md#libcohomologyprojectivelinelinechernclass), [`Lib.Cohomology.ProperBaseChange.FieldExtension`](Lib.Cohomology.md#libcohomologyproperbasechangefieldextension)

**Used by**  [`Lib.Cohomology.Kunneth.LerayHirschBasis`](Lib.Cohomology.md#libcohomologykunnethlerayhirschbasis)

## Lib.Cohomology.Kunneth.LerayHirschBasis

[Source](../../GRH/src/Lib/Cohomology/Kunneth/LerayHirschBasis.lean) · 88 lines in the indexed edition

```text
Known result: The Künneth formula over a field for mod-ℓ étale cohomology, in Leray–Hirsch form.
Here it is stated only over the special fibre of an absolutely integrally closed local domain. A
basis of the cohomology over the residue field, containing a given non-zero class, stays a basis
over every test ring of the special fibre. Source: SGA 4; Milne, Étale Cohomology, Ch. VI.

This file: Künneth in Leray–Hirsch form over the special fibre, passed from geometric points to
tests.
```

**Imports**  [`Lib.Cohomology.ProperBaseChange.PointwiseTests`](Lib.Cohomology.md#libcohomologyproperbasechangepointwisetests)

**Used by**  [`Lib.Cohomology.ProjectiveLine.NormalizationPullback`](Lib.Cohomology.md#libcohomologyprojectivelinenormalizationpullback)

## Lib.Cohomology.PointClass.LocusEquations

[Source](../../GRH/src/Lib/Cohomology/PointClass/LocusEquations.lean) · 100 lines in the indexed edition

```text
Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles
(known result; see Lib.Cohomology.PointClass.GaloisRep).

Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck symbols)
(known result; see Lib.Cohomology.Hodge.FixedPointFormula).

This file: Projective space as functor with standard atlas; a map P^d×P¹ to P^{d+1}. Functions
cutting out the locus where two points agree; basic properties.
```

**Imports**  [`Lib.General.Geometry.EtaleCharts`](Lib.General.md#libgeneralgeometryetalecharts)

**Used by**  [`Lib.Cohomology.ProjectiveLine.NormalizationPullback`](Lib.Cohomology.md#libcohomologyprojectivelinenormalizationpullback), [`Lib.Cohomology.WoodsHole.IsolatedCoincidences`](Lib.Cohomology.md#libcohomologywoodsholeisolatedcoincidences)

## Lib.Cohomology.PointClass.HomogeneousCoords

[Source](../../GRH/src/Lib/Cohomology/PointClass/HomogeneousCoords.lean) · 257 lines in the indexed edition

```text
Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles
(known result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Homogeneous Noether normalisation and Galois closure of the cone over a variety.
Homogeneous coordinates of points under a projective embedding; global functions constant on
components.
```

**Imports**  [`Lib.General.Geometry.ProperAtlas`](Lib.General.md#libgeneralgeometryproperatlas)

**Used by**  [`Lib.Cohomology.ProjectiveLine.NormalizationPullback`](Lib.Cohomology.md#libcohomologyprojectivelinenormalizationpullback)

## Lib.Cohomology.ProjectiveLine.NormalizationPullback

[Source](../../GRH/src/Lib/Cohomology/ProjectiveLine/NormalizationPullback.lean) · 589 lines in the indexed edition

```text
Known result: The Kummer sequence, the Chern class of O(1) and the projective line formula
(tilted O/p coefficients). Here the formula H(P¹×S) = H(S) ⊕ H(S)·η is given in Leray–Hirsch form
for a coefficient theory on test rings. For tilted O/p coefficients it comes from the perfected
projective line, glued from two perfect discs. Source: SGA 4½; SGA 5 VII (Jouanolou); Milne, Étale
Cohomology VI.10; Scholze, p-adic Hodge theory for rigid-analytic varieties.

Comparison of cohomology theories by duality, using a diagonal kernel on products of P¹. For torsion
coefficient theories in which the projective line is computed, a class supported on the diagonal of
(P¹)^d carries finiteness and comparison from the point to standard étale charts over affine space.
Source: for the known theorems, SGA 4, SGA 4½ Finitude/Dualité; Faltings, Scholze primitive
comparison; the route is in the spirit of Dold–Puppe dualisability.

Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles (known
result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Projective line formula for tilted O/p coefficients via a left inverse of cup with η.
Projective line formula for mod-l cohomology over bases mapping to fields or C_p. Loci keeping
coincidences among finitely many maps to a proper functor form a cover. Comparison property for
opens of affine space in (P¹)^d and standard étale charts. Pull-back along a finite linear
projection to projective space is injective (transfer).
```

**Imports**  [`Lib.PadicComparison.Primitive.TiltedTheory`](Lib.PadicComparison.md#libpadiccomparisonprimitivetiltedtheory), [`Lib.Cohomology.ProjectiveLine.PerfectLine`](Lib.Cohomology.md#libcohomologyprojectivelineperfectline), [`Lib.PadicComparison.Duality.IntegrationOverLine`](Lib.PadicComparison.md#libpadiccomparisondualityintegrationoverline), [`Lib.Cohomology.Kunneth.LerayHirschBasis`](Lib.Cohomology.md#libcohomologykunnethlerayhirschbasis), [`Lib.Cohomology.PointClass.LocusEquations`](Lib.Cohomology.md#libcohomologypointclasslocusequations), [`Lib.Cohomology.PointClass.HomogeneousCoords`](Lib.Cohomology.md#libcohomologypointclasshomogeneouscoords)

**Used by**  [`Lib.Cohomology.SmoothBaseChange.SmoothBaseChange`](Lib.Cohomology.md#libcohomologysmoothbasechangesmoothbasechange), [`Lib.PadicComparison.CrystallineFrobenius.DenseRelation`](Lib.PadicComparison.md#libpadiccomparisoncrystallinefrobeniusdenserelation), [`Lib.Cohomology.PointClass.LinePointClass`](Lib.Cohomology.md#libcohomologypointclasslinepointclass)

## Lib.Cohomology.Etale.EllAdicCohomology

[Source](../../GRH/src/Lib/Cohomology/Etale/EllAdicCohomology.lean) · 87 lines in the indexed edition

```text
Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

Part of: Derived completeness for a principal ideal: Nakayama, finiteness, completed base change
(known result; see Lib.PadicComparison.Completion.RootSystems).

This file: Geometric l-adic cohomology with Galois action; reduction from Z_l to F_l
coefficients.
```

**Imports**  [`Lib.PadicComparison.Crystalline.PeriodLifting`](Lib.PadicComparison.md#libpadiccomparisoncrystallineperiodlifting)

**Used by**  [`Lib.PadicComparison.Primitive.PrimitivePeriods`](Lib.PadicComparison.md#libpadiccomparisonprimitiveprimitiveperiods), [`Lib.PadicComparison.CrystallineFrobenius.DenseRelation`](Lib.PadicComparison.md#libpadiccomparisoncrystallinefrobeniusdenserelation)

## Lib.Cohomology.SmoothBaseChange.SmoothBaseChange

[Source](../../GRH/src/Lib/Cohomology/SmoothBaseChange/SmoothBaseChange.lean) · 87 lines in the indexed edition

```text
Known result: Smooth base change, stating that restriction to the generic fibre is bijective on
cohomology. Here it is proved for schemes covered by finitely many pieces étale over tori, not
assumed proper, over the valuation ring of a place above p of an algebraic closure of Q, with
constant coefficients F_ℓ and ℓ invertible. It is deduced from proper base change and duality on
products of projective lines. Source: Artin, SGA 4 Exp. XV 2.1, XVI 1.2 (1973); Stacks Project Tag
0EYQ; for the route through the class of the diagonal Zavyalov, Poincaré duality in abstract
6-functor formalisms (arXiv 2301.03821) and Li-Reinecke-Zavyalov (arXiv 2410.08200).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Duality comparison globalised; smooth schemes over valuation rings keep cohomology on the
generic fibre.
```

**Imports**  [`Lib.ClassField.Places.DecompositionLocal`](Lib.ClassField.md#libclassfieldplacesdecompositionlocal), [`Lib.Cohomology.ProjectiveLine.NormalizationPullback`](Lib.Cohomology.md#libcohomologyprojectivelinenormalizationpullback), [`Lib.General.Geometry.ChartedSchemes`](Lib.General.md#libgeneralgeometrychartedschemes), [`Lib.PadicComparison.Primitive.PrimitivePeriods`](Lib.PadicComparison.md#libpadiccomparisonprimitiveprimitiveperiods)

**Used by**  [`Lib.PadicComparison.Primitive.PrimitiveComparison`](Lib.PadicComparison.md#libpadiccomparisonprimitiveprimitivecomparison)

## Lib.Cohomology.WoodsHole.IsolatedCoincidences

[Source](../../GRH/src/Lib/Cohomology/WoodsHole/IsolatedCoincidences.lean) · 82 lines in the indexed edition

```text
Part of: Half of the holomorphic Lefschetz (Woods Hole) formula for h-forms and correspondences
(known result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Reduced coincidences of two maps are finitely many; local Jacobian terms.
```

**Imports**  [`Lib.Cohomology.PointClass.LocusEquations`](Lib.Cohomology.md#libcohomologypointclasslocusequations)

**Used by**  [`Lib.Cohomology.Hodge.PointClass`](Lib.Cohomology.md#libcohomologyhodgepointclass)

## Lib.Cohomology.Hodge.DepthVanishing

[Source](../../GRH/src/Lib/Cohomology/Hodge/DepthVanishing.lean) · 101 lines in the indexed edition

```text
Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).

This file: Local cohomology vanishes below the depth; Zariski descent for Hodge tests.
```

**Imports**  [`Lib.General.Geometry.ChartedSchemes`](Lib.General.md#libgeneralgeometrychartedschemes)

**Used by**  [`Lib.Cohomology.Hodge.Kunneth`](Lib.Cohomology.md#libcohomologyhodgekunneth)

## Lib.Cohomology.Hodge.Kunneth

[Source](../../GRH/src/Lib/Cohomology/Hodge/Kunneth.lean) · 78 lines in the indexed edition

```text
Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).

This file: Künneth formula in Hodge cohomology, surjectivity of the cross product.
```

**Imports**  [`Lib.Cohomology.Duality.Contraction`](Lib.Cohomology.md#libcohomologydualitycontraction), [`Lib.Cohomology.Hodge.DepthVanishing`](Lib.Cohomology.md#libcohomologyhodgedepthvanishing)

**Used by**  [`Lib.Cohomology.Hodge.GrothendieckSymbol`](Lib.Cohomology.md#libcohomologyhodgegrothendiecksymbol)

## Lib.Cohomology.Hodge.GrothendieckSymbol

[Source](../../GRH/src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean) · 170 lines in the indexed edition

```text
Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).

Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles (known
result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Grothendieck symbols [dT/T]: definition, transformation law, multiplicativity, degree-one
form.
```

**Imports**  [`Lib.Cohomology.Hodge.Kunneth`](Lib.Cohomology.md#libcohomologyhodgekunneth)

**Used by**  [`Lib.Cohomology.Hodge.PointClass`](Lib.Cohomology.md#libcohomologyhodgepointclass)

## Lib.Cohomology.Hodge.PointClass

[Source](../../GRH/src/Lib/Cohomology/Hodge/PointClass.lean) · 117 lines in the indexed edition

```text
Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).

This file: Class of a rational point in Hodge cohomology; independence of choices, excision,
sums.
```

**Imports**  [`Lib.Cohomology.WoodsHole.IsolatedCoincidences`](Lib.Cohomology.md#libcohomologywoodsholeisolatedcoincidences), [`Lib.Cohomology.Hodge.GrothendieckSymbol`](Lib.Cohomology.md#libcohomologyhodgegrothendiecksymbol)

**Used by**  [`Lib.Cohomology.PointClass.LinePointClass`](Lib.Cohomology.md#libcohomologypointclasslinepointclass), [`Lib.Cohomology.Hodge.DiagonalClass`](Lib.Cohomology.md#libcohomologyhodgediagonalclass)

## Lib.Cohomology.PointClass.LinePointClass

[Source](../../GRH/src/Lib/Cohomology/PointClass/LinePointClass.lean) · 141 lines in the indexed edition

```text
Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles
(known result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Hodge–Tate image of dX/X is the units extension class mod (ker θ)². Cup product with
the Hodge–Tate image of a point class on P¹ is injective.
```

**Imports**  [`Lib.Cohomology.ProjectiveLine.NormalizationPullback`](Lib.Cohomology.md#libcohomologyprojectivelinenormalizationpullback), [`Lib.PadicComparison.HodgeTate.GaloisTwist`](Lib.PadicComparison.md#libpadiccomparisonhodgetategaloistwist), [`Lib.Cohomology.Hodge.PointClass`](Lib.Cohomology.md#libcohomologyhodgepointclass)

**Used by**  [`Lib.Cohomology.PointClass.ProjectivePointClass`](Lib.Cohomology.md#libcohomologypointclassprojectivepointclass)

## Lib.Cohomology.Hodge.DiagonalClass

[Source](../../GRH/src/Lib/Cohomology/Hodge/DiagonalClass.lean) · 52 lines in the indexed edition

```text
Part of: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
symbols) (known result; see Lib.Cohomology.Hodge.FixedPointFormula).

This file: Class of the diagonal in Hodge cohomology, glued from local Grothendieck symbols.
```

**Imports**  [`Lib.Cohomology.Hodge.PointClass`](Lib.Cohomology.md#libcohomologyhodgepointclass)

**Used by**  [`Lib.Cohomology.Hodge.FixedPointFormula`](Lib.Cohomology.md#libcohomologyhodgefixedpointformula)

## Lib.Cohomology.Hodge.FixedPointFormula

[Source](../../GRH/src/Lib/Cohomology/Hodge/FixedPointFormula.lean) · 113 lines in the indexed edition

```text
Known result: Class of the diagonal and Künneth surjectivity in Hodge cohomology (Grothendieck
symbols). The setting here is smooth separated varieties with a finite atlas in characteristic 0,
with cohomology taken as Ext of functors. These files give only surjectivity of the Künneth map for
X×X, and the pull-back of the diagonal class along reduced coincidences as a weighted sum of point
classes. Source: Stacks Project, tags 0BEC (Künneth) and 0G82 (Gysin maps); A. Chatzistamatiou, K.
Rülling, Higher direct images of the structure sheaf in positive characteristic, Algebra & Number
Theory 5 (2011) 693-775, sections 2-3; V. Srinivas, Gysin maps and cycle classes for Hodge
cohomology, Proc. Indian Acad. Sci. Math. Sci. 103 (1993) 209-247; Hartshorne, Residues and Duality
(1966) III.9 for the symbol.

Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles (known
result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Pull-back of the diagonal class is a weighted sum of point classes.
```

**Imports**  [`Lib.Cohomology.Hodge.DiagonalClass`](Lib.Cohomology.md#libcohomologyhodgediagonalclass)

**Used by**  [`Lib.Cohomology.PointClass.PointClassProduct`](Lib.Cohomology.md#libcohomologypointclasspointclassproduct)

## Lib.Cohomology.PointClass.PointClassProduct

[Source](../../GRH/src/Lib/Cohomology/PointClass/PointClassProduct.lean) · 40 lines in the indexed edition

```text
Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles
(known result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Hodge class of a point of a product is the product of point classes.
```

**Imports**  [`Lib.Cohomology.Hodge.FixedPointFormula`](Lib.Cohomology.md#libcohomologyhodgefixedpointformula)

**Used by**  [`Lib.Cohomology.PointClass.ProjectivePointClass`](Lib.Cohomology.md#libcohomologypointclassprojectivepointclass)

## Lib.Cohomology.PointClass.ProjectivePointClass

[Source](../../GRH/src/Lib/Cohomology/PointClass/ProjectivePointClass.lean) · 63 lines in the indexed edition

```text
Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles
(known result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Hodge–Tate map does not kill the class of a point of projective space.
```

**Imports**  [`Lib.Cohomology.PointClass.LinePointClass`](Lib.Cohomology.md#libcohomologypointclasslinepointclass), [`Lib.Cohomology.PointClass.PointClassProduct`](Lib.Cohomology.md#libcohomologypointclasspointclassproduct)

**Used by**  [`Lib.Cohomology.PointClass.GaloisRep`](Lib.Cohomology.md#libcohomologypointclassgaloisrep)

## Lib.Cohomology.PointClass.GaloisRep

[Source](../../GRH/src/Lib/Cohomology/PointClass/GaloisRep.lean) · 259 lines in the indexed edition

```text
Known result: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles.
Only non-vanishing and linear independence of the distinct point classes are proved, without duality
or a trace map. The proof treats first P¹, then projective space by products, then a smooth
projective variety by transfer along a finite linear projection. Source: Faltings, p-adic Hodge
theory, JAMS 1 (1988) (compatibility with traces and cycle classes); for the transfer,
Suslin–Voevodsky, Singular homology of abstract algebraic varieties, Invent. Math. 123 (1996),
§§4–6.

Known result: Galois representation cut out of cohomology by a Hecke eigensystem; Eichler-Shimura.
Here the representation is a quotient of total cohomology, not an isotypic part. No dimension or
semisimplicity is claimed, only good reduction, annihilation by the Hecke polynomial and occurrence
of given Hodge-Tate weights. Source: Deligne, Formes modulaires et représentations l-adiques, Sém.
Bourbaki 355 (1969), Thm 4.9; Harris and Taylor, The geometry and cohomology of some simple Shimura
varieties (2001), ch. VII; Wedhorn, Congruence relations on some Shimura varieties, J. reine angew.
Math. 524 (2000).

Known result: Half of the holomorphic Lefschetz (Woods Hole) formula for h-forms and
correspondences. No trace is computed here. If a combination of pull-backs kills the Hodge–Tate
images of the Hodge classes of weight h, then the z^h coefficients of the local terms
det(1−zA)/det(1−A) at simple coincidences add up to zero. Source: M. F. Atiyah, R. Bott, A Lefschetz
fixed point formula for elliptic complexes II, Ann. of Math. 88 (1968) 451-491; G. Kondyrev, A.
Prikhodko, Holomorphic Atiyah-Bott formula for correspondences, Arnold Math. J. (2022); SGA5 III
6.12.

This file: Hodge–Tate images of distinct point classes on a projective variety are linearly
independent. Half of holomorphic Lefschetz formula: killed Hodge–Tate classes force vanishing local
term sums. Galois representation from cohomology: good reduction, Eichler–Shimura relation,
Hodge–Tate weights.
```

**Imports**  [`Lib.Shimura.Eigenspace.EigenQuotient`](Lib.Shimura.md#libshimuraeigenspaceeigenquotient), [`Lib.PadicComparison.HodgeTate.HodgeTateVectors`](Lib.PadicComparison.md#libpadiccomparisonhodgetatehodgetatevectors), [`Lib.General.Geometry.Lefschetz`](Lib.General.md#libgeneralgeometrylefschetz), [`Lib.Cohomology.PointClass.ProjectivePointClass`](Lib.Cohomology.md#libcohomologypointclassprojectivepointclass)

**Used by**  [`Lib.GaloisRep.Main.SeedRepresentation`](Lib.GaloisRep.md#libgaloisrepmainseedrepresentation)
