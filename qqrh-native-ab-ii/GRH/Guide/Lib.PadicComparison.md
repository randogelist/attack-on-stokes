# Lib.PadicComparison

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## Lib.PadicComparison.Crystalline.CrystallineTests

[Source](../../GRH/src/Lib/PadicComparison/Crystalline/CrystallineTests.lean) · 50 lines in the indexed edition

```text
Part of: Crystalline comparison: p-adic étale cohomology with good reduction is crystalline
(known result; see Lib.PadicComparison.Crystalline.CrystallineClasses).

This file: Divided power ideal, p-complete torsion-free algebras, reduction modulo divided
powers.
```

**Imports**  [`Lib.General.Geometry.LocalTerms`](Lib.General.md#libgeneralgeometrylocalterms), [`Lib.PadicHodge.PeriodRings.Ainf`](Lib.PadicHodge.md#libpadichodgeperiodringsainf)

**Used by**  [`Lib.PadicComparison.Descent.ReductionModP`](Lib.PadicComparison.md#libpadiccomparisondescentreductionmodp)

## Lib.PadicComparison.Descent.ReductionModP

[Source](../../GRH/src/Lib/PadicComparison/Descent/ReductionModP.lean) · 255 lines in the indexed edition

```text
Part of: Almost acyclicity of the structure sheaf for the v-topology (known result; see
Lib.PadicComparison.Descent.AlmostAcyclic).

Part of: Primitive comparison theorem and period isomorphism (known result; see
Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology).

This file: p-adic tests, their tilts, Witt and completion functors, base change of coefficients.
Locally constant functions on Spec, flatness over Bezout domains, torsion-free tensors, Witt
vectors.
```

**Imports**  [`Lib.General.Algebra.MultivariateHensel`](Lib.General.md#libgeneralalgebramultivariatehensel), [`Lib.PadicComparison.Crystalline.CrystallineTests`](Lib.PadicComparison.md#libpadiccomparisoncrystallinecrystallinetests), [`Lib.PadicHodge.PeriodRings.ThetaKernel`](Lib.PadicHodge.md#libpadichodgeperiodringsthetakernel)

**Used by**  [`Lib.General.Algebra.TensorCohomology`](Lib.General.md#libgeneralalgebratensorcohomology), [`Lib.Cohomology.ProperBaseChange.KummerLine`](Lib.Cohomology.md#libcohomologyproperbasechangekummerline)

## Lib.PadicComparison.Descent.TestCover

[Source](../../GRH/src/Lib/PadicComparison/Descent/TestCover.lean) · 110 lines in the indexed edition

```text
Part of: Almost acyclicity of the structure sheaf for the v-topology (known result; see
Lib.PadicComparison.Descent.AlmostAcyclic).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: One test covers all points; dévissage from representables to affinely covered
functors.
```

**Imports**  [`Lib.General.Geometry.OpenSubfunctors`](Lib.General.md#libgeneralgeometryopensubfunctors), [`Lib.Cohomology.ProperBaseChange.ValuativeDensity`](Lib.Cohomology.md#libcohomologyproperbasechangevaluativedensity)

**Used by**  [`Lib.PadicComparison.Descent.VDescent`](Lib.PadicComparison.md#libpadiccomparisondescentvdescent)

## Lib.PadicComparison.Descent.VDescent

[Source](../../GRH/src/Lib/PadicComparison/Descent/VDescent.lean) · 251 lines in the indexed edition

```text
Part of: Almost acyclicity of the structure sheaf for the v-topology (known result; see
Lib.PadicComparison.Descent.AlmostAcyclic).

This file: v-covers of perfect rings descend: follow a class by Zorn to a valuation ring.
```

**Imports**  [`Lib.Cohomology.Etale.RelativeChains`](Lib.Cohomology.md#libcohomologyetalerelativechains), [`Lib.PadicComparison.Descent.TestCover`](Lib.PadicComparison.md#libpadiccomparisondescenttestcover)

**Used by**  [`Lib.PadicComparison.Descent.AlmostAcyclic`](Lib.PadicComparison.md#libpadiccomparisondescentalmostacyclic)

## Lib.PadicComparison.Completion.RootSystems

[Source](../../GRH/src/Lib/PadicComparison/Completion/RootSystems.lean) · 290 lines in the indexed edition

```text
Known result: Derived completeness for a principal ideal, with Nakayama, finiteness and
completed base change. Only a principal ideal, modules and Ext groups are treated here, and
completeness is the bijectivity of x_n - a x_(n+1) on sequences. Base change is for modules of
finite rank over a discrete valuation ring, where bounded torsion is shown by hand. Source: Stacks
Project 091N, 091P, 0G1U, 09BA, 0CQY; B. Bhatt, Torsion completions are bounded, JPAA (2019); L.
Positselski, Contraadjusted modules, contramodules, and reduced cotorsion modules, arXiv 1605.03934.

This file: Derived completeness: Nakayama, retracts, cohomology, comparison mod a, completed base
change. Tilting preserves products of two p-adic tests; product-preserving functors keep bijective
pairs. Period pairs; period sheaf on p-adic tests is additive; p♭ kills coefficients modulo p.
Functor of root systems with generator acting through roots of unity.
```

**Imports**  [`Lib.PadicHodge.PeriodRings.BdR`](Lib.PadicHodge.md#libpadichodgeperiodringsbdr), [`Lib.Cohomology.ProperBaseChange.ValuativeDensity`](Lib.Cohomology.md#libcohomologyproperbasechangevaluativedensity)

**Used by**  [`Lib.PadicComparison.Crystalline.TestGenericFibre`](Lib.PadicComparison.md#libpadiccomparisoncrystallinetestgenericfibre)

## Lib.PadicComparison.Crystalline.TestGenericFibre

[Source](../../GRH/src/Lib/PadicComparison/Crystalline/TestGenericFibre.lean) · 122 lines in the indexed edition

```text
Part of: Crystalline comparison: p-adic étale cohomology with good reduction is crystalline
(known result; see Lib.PadicComparison.Crystalline.CrystallineClasses).

This file: Completed divided power envelope, its universal property, lifts from perfect rings and
Witt vectors.
```

**Imports**  [`Lib.PadicComparison.Completion.RootSystems`](Lib.PadicComparison.md#libpadiccomparisoncompletionrootsystems)

**Used by**  [`Lib.PadicComparison.Crystalline.PeriodLifting`](Lib.PadicComparison.md#libpadiccomparisoncrystallineperiodlifting), [`Lib.PadicComparison.HodgeTate.GenericFibreTests`](Lib.PadicComparison.md#libpadiccomparisonhodgetategenericfibretests)

## Lib.PadicComparison.Crystalline.PeriodLifting

[Source](../../GRH/src/Lib/PadicComparison/Crystalline/PeriodLifting.lean) · 138 lines in the indexed edition

```text
Part of: Crystalline comparison: p-adic étale cohomology with good reduction is crystalline
(known result; see Lib.PadicComparison.Crystalline.CrystallineClasses).

Part of: Primitive comparison theorem and period isomorphism (known result; see
Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology).

This file: Basis of the envelope; gamma-1 is onto with constant invariants (crystalline Poincare
lemma). Almost comparison modulo p lifts to completed Witt coefficients after inverting tau.
```

**Imports**  [`Lib.PadicComparison.Crystalline.TestGenericFibre`](Lib.PadicComparison.md#libpadiccomparisoncrystallinetestgenericfibre)

**Used by**  [`Lib.PadicComparison.Descent.AlmostAcyclic`](Lib.PadicComparison.md#libpadiccomparisondescentalmostacyclic), [`Lib.Cohomology.Etale.EllAdicCohomology`](Lib.Cohomology.md#libcohomologyetaleelladiccohomology)

## Lib.PadicComparison.Descent.AlmostAcyclic

[Source](../../GRH/src/Lib/PadicComparison/Descent/AlmostAcyclic.lean) · 55 lines in the indexed edition

```text
Known result: Almost acyclicity of the structure sheaf for the v-topology. It is stated here for
any perfect algebra over the tilt of O_C, as cohomology on products of complete absolutely
integrally closed valuation rings, modulo p♭. The maximal ideal is put into the coefficients so that
the result is exact, and the proof passes to a valuation ring. Source: P. Scholze, Étale cohomology
of diamonds, arXiv 1709.07343 (2017), Theorem 8.7, Proposition 8.8; for perfect rings B. Bhatt, P.
Scholze, Projectivity of the Witt vector affine Grassmannian, Invent. Math. 209 (2017), Theorem 4.1;
for the points argument O. Gabber, S. Kelly, Points in algebraic geometry, J. Pure Appl. Algebra 219
(2015), Theorem 2.3.

This file: Almost acyclicity of the tilted structure sheaf for perfect algebras on p-adic tests.
```

**Imports**  [`Lib.PadicComparison.Descent.VDescent`](Lib.PadicComparison.md#libpadiccomparisondescentvdescent), [`Lib.PadicComparison.Crystalline.PeriodLifting`](Lib.PadicComparison.md#libpadiccomparisoncrystallineperiodlifting)

**Used by**  [`Lib.PadicComparison.Primitive.TiltedTheory`](Lib.PadicComparison.md#libpadiccomparisonprimitivetiltedtheory), [`Lib.Cohomology.ProjectiveLine.PerfectLine`](Lib.Cohomology.md#libcohomologyprojectivelineperfectline), [`Lib.General.Geometry.ChartedSchemes`](Lib.General.md#libgeneralgeometrychartedschemes)

## Lib.PadicComparison.HodgeTate.GenericFibreTests

[Source](../../GRH/src/Lib/PadicComparison/HodgeTate/GenericFibreTests.lean) · 206 lines in the indexed edition

```text
Part of: Hodge–Tate map from Hodge cohomology to p-adic étale cohomology (known result; see
Lib.PadicComparison.HodgeTate.HodgeTateVectors).

This file: Relative ring B_dR+/ξ² on p-adic tests as square-zero extension of the generic fibre.
```

**Imports**  [`Lib.PadicComparison.Crystalline.TestGenericFibre`](Lib.PadicComparison.md#libpadiccomparisoncrystallinetestgenericfibre)

**Used by**  [`Lib.PadicComparison.HodgeTate.HodgeTatePairs`](Lib.PadicComparison.md#libpadiccomparisonhodgetatehodgetatepairs)

## Lib.PadicComparison.HodgeTate.HodgeTatePairs

[Source](../../GRH/src/Lib/PadicComparison/HodgeTate/HodgeTatePairs.lean) · 142 lines in the indexed edition

```text
Part of: Hodge–Tate map from Hodge cohomology to p-adic étale cohomology (known result; see
Lib.PadicComparison.HodgeTate.HodgeTateVectors).

This file: Tests with affine spaces of lifts modulo ξ², contraction class and its powers.
```

**Imports**  [`Lib.Cohomology.Duality.Contraction`](Lib.Cohomology.md#libcohomologydualitycontraction), [`Lib.PadicComparison.HodgeTate.GenericFibreTests`](Lib.PadicComparison.md#libpadiccomparisonhodgetategenericfibretests)

**Used by**  [`Lib.PadicComparison.Primitive.TiltedTheory`](Lib.PadicComparison.md#libpadiccomparisonprimitivetiltedtheory), [`Lib.Cohomology.ProjectiveLine.PerfectLine`](Lib.Cohomology.md#libcohomologyprojectivelineperfectline), [`Lib.PadicComparison.HodgeTate.HodgeTateMap`](Lib.PadicComparison.md#libpadiccomparisonhodgetatehodgetatemap)

## Lib.PadicComparison.Primitive.TiltedTheory

[Source](../../GRH/src/Lib/PadicComparison/Primitive/TiltedTheory.lean) · 73 lines in the indexed edition

```text
Part of: Primitive comparison theorem and period isomorphism (known result; see
Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology).

This file: Comparison map from F_p to the tilt; tilted coefficients form a theory with supports.
```

**Imports**  [`Lib.PadicComparison.Descent.AlmostAcyclic`](Lib.PadicComparison.md#libpadiccomparisondescentalmostacyclic), [`Lib.PadicComparison.HodgeTate.HodgeTatePairs`](Lib.PadicComparison.md#libpadiccomparisonhodgetatehodgetatepairs)

**Used by**  [`Lib.Cohomology.ProjectiveLine.NormalizationPullback`](Lib.Cohomology.md#libcohomologyprojectivelinenormalizationpullback), [`Lib.PadicComparison.Primitive.PrimitivePeriods`](Lib.PadicComparison.md#libpadiccomparisonprimitiveprimitiveperiods)

## Lib.PadicComparison.Duality.MovingKernel

[Source](../../GRH/src/Lib/PadicComparison/Duality/MovingKernel.lean) · 78 lines in the indexed edition

```text
Part of: Comparison of cohomology theories by duality: a diagonal kernel on products of P¹
(known result; see Lib.Cohomology.ProjectiveLine.NormalizationPullback).

This file: Moving a supported kernel class between points of (P^1)^d one coordinate at a time.
```

**Imports**  [`Lib.Cohomology.ProjectiveLine.LineChernClass`](Lib.Cohomology.md#libcohomologyprojectivelinelinechernclass)

**Used by**  [`Lib.PadicComparison.Duality.IntegrationOverLine`](Lib.PadicComparison.md#libpadiccomparisondualityintegrationoverline)

## Lib.PadicComparison.Duality.IntegrationOverLine

[Source](../../GRH/src/Lib/PadicComparison/Duality/IntegrationOverLine.lean) · 216 lines in the indexed edition

```text
Part of: Comparison of cohomology theories by duality: a diagonal kernel on products of P¹
(known result; see Lib.Cohomology.ProjectiveLine.NormalizationPullback).

This file: Integration along P¹, natural operations, retract argument with the diagonal kernel on
(P¹)^d.
```

**Imports**  [`Lib.PadicComparison.Duality.MovingKernel`](Lib.PadicComparison.md#libpadiccomparisondualitymovingkernel)

**Used by**  [`Lib.Cohomology.ProjectiveLine.NormalizationPullback`](Lib.Cohomology.md#libcohomologyprojectivelinenormalizationpullback)

## Lib.PadicComparison.Primitive.PrimitivePeriods

[Source](../../GRH/src/Lib/PadicComparison/Primitive/PrimitivePeriods.lean) · 64 lines in the indexed edition

```text
Part of: Primitive comparison theorem and period isomorphism (known result; see
Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology).

This file: Primitive comparison modulo p lifts to period-ring coefficients.
```

**Imports**  [`Lib.Cohomology.Etale.EllAdicCohomology`](Lib.Cohomology.md#libcohomologyetaleelladiccohomology), [`Lib.PadicComparison.Primitive.TiltedTheory`](Lib.PadicComparison.md#libpadiccomparisonprimitivetiltedtheory)

**Used by**  [`Lib.Cohomology.SmoothBaseChange.SmoothBaseChange`](Lib.Cohomology.md#libcohomologysmoothbasechangesmoothbasechange)

## Lib.PadicComparison.Primitive.PrimitiveComparison

[Source](../../GRH/src/Lib/PadicComparison/Primitive/PrimitiveComparison.lean) · 106 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

Part of: Primitive comparison theorem and period isomorphism (known result; see
Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology).

This file: Primitive comparison and finiteness of mod p cohomology for smooth proper varieties.
```

**Imports**  [`Lib.Cohomology.SmoothBaseChange.SmoothBaseChange`](Lib.Cohomology.md#libcohomologysmoothbasechangesmoothbasechange)

**Used by**  [`Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology`](Lib.PadicComparison.md#libpadiccomparisoncrystallinefrobeniuscrystallinecohomology)

## Lib.PadicComparison.HodgeTate.HodgeTateMap

[Source](../../GRH/src/Lib/PadicComparison/HodgeTate/HodgeTateMap.lean) · 110 lines in the indexed edition

```text
Part of: Hodge–Tate map from Hodge cohomology to p-adic étale cohomology (known result; see
Lib.PadicComparison.HodgeTate.HodgeTateVectors).

This file: Hodge–Tate map in weight h: definition, naturality, scaling, multiplicativity.
```

**Imports**  [`Lib.PadicComparison.HodgeTate.HodgeTatePairs`](Lib.PadicComparison.md#libpadiccomparisonhodgetatehodgetatepairs)

**Used by**  [`Lib.PadicComparison.HodgeTate.GaloisTwist`](Lib.PadicComparison.md#libpadiccomparisonhodgetategaloistwist)

## Lib.PadicComparison.HodgeTate.GaloisTwist

[Source](../../GRH/src/Lib/PadicComparison/HodgeTate/GaloisTwist.lean) · 112 lines in the indexed edition

```text
Part of: Hodge–Tate map from Hodge cohomology to p-adic étale cohomology (known result; see
Lib.PadicComparison.HodgeTate.HodgeTateVectors).

This file: For smooth spaces, forgetting first-order lifts of points preserves cohomology. Galois
twist of p-adic tests scales μ by the cyclotomic character, preserves contraction class.
```

**Imports**  [`Lib.PadicComparison.HodgeTate.HodgeTateMap`](Lib.PadicComparison.md#libpadiccomparisonhodgetatehodgetatemap)

**Used by**  [`Lib.PadicComparison.HodgeTate.GaloisWeight`](Lib.PadicComparison.md#libpadiccomparisonhodgetategaloisweight), [`Lib.Cohomology.PointClass.LinePointClass`](Lib.Cohomology.md#libcohomologypointclasslinepointclass)

## Lib.PadicComparison.HodgeTate.GaloisWeight

[Source](../../GRH/src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean) · 44 lines in the indexed edition

```text
Part of: Hodge–Tate map from Hodge cohomology to p-adic étale cohomology (known result; see
Lib.PadicComparison.HodgeTate.HodgeTateVectors).

This file: Galois acts on Hodge–Tate images of degree h through a cyclotomic power.
```

**Imports**  [`Lib.PadicComparison.HodgeTate.GaloisTwist`](Lib.PadicComparison.md#libpadiccomparisonhodgetategaloistwist)

**Used by**  [`Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology`](Lib.PadicComparison.md#libpadiccomparisoncrystallinefrobeniuscrystallinecohomology)

## Lib.PadicComparison.CrystallineFrobenius.DenseRelation

[Source](../../GRH/src/Lib/PadicComparison/CrystallineFrobenius/DenseRelation.lean) · 74 lines in the indexed edition

```text
Part of: Congruence relation for the crystalline Frobenius (known result; see
Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Transfer: rational cohomology of the base is the invariants of a Galois cover. Relation
among field points of special fibre holds locally modulo z on tests.
```

**Imports**  [`Lib.Shimura.AbelianScheme.Specialisation`](Lib.Shimura.md#libshimuraabelianschemespecialisation), [`Lib.Cohomology.Etale.EllAdicCohomology`](Lib.Cohomology.md#libcohomologyetaleelladiccohomology), [`Lib.Cohomology.ProjectiveLine.NormalizationPullback`](Lib.Cohomology.md#libcohomologyprojectivelinenormalizationpullback)

**Used by**  [`Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology`](Lib.PadicComparison.md#libpadiccomparisoncrystallinefrobeniuscrystallinecohomology)

## Lib.PadicComparison.Crystalline.CrystallineEtale

[Source](../../GRH/src/Lib/PadicComparison/Crystalline/CrystallineEtale.lean) · 192 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

Part of: Crystalline comparison: p-adic étale cohomology with good reduction is crystalline (known
result; see Lib.PadicComparison.Crystalline.CrystallineClasses).

This file: A_max as Frobenius-twisted A_inf-algebra; map from O_C to A_max modulo divided powers.
Étale algebras lift along surjections; étale over perfect is perfect. Crystalline comparison is
bijective on algebras etale over a perfectoid torus.
```

**Imports**  [`Lib.General.Geometry.ChartedSchemes`](Lib.General.md#libgeneralgeometrychartedschemes)

**Used by**  [`Lib.PadicComparison.ToricTower.CrystallineLines`](Lib.PadicComparison.md#libpadiccomparisontorictowercrystallinelines)

## Lib.PadicComparison.ToricTower.CrystallineLines

[Source](../../GRH/src/Lib/PadicComparison/ToricTower/CrystallineLines.lean) · 173 lines in the indexed edition

```text
Known result: Faltings' toric towers and their Koszul complexes. The proof here treats one
variable at a time and uses the discrete monoid generated by one automorphism in place of continuous
cohomology of Z_p^d. Wang sequences therefore replace the Koszul complex. Source: P. Scholze, p-adic
Hodge theory for rigid-analytic varieties, Forum Math. Pi 1 (2013), Lemmas 4.5 and 5.5; Bhatt,
Morrow, Scholze 2018, Lemma 7.3; Stacks project, tag 0EBS; G. Faltings, p-adic Hodge theory, J.
Amer. Math. Soc. 1 (1988).

Part of: Crystalline comparison: p-adic étale cohomology with good reduction is crystalline (known
result; see Lib.PadicComparison.Crystalline.CrystallineClasses).

This file: Periodic functions represent root systems of a unit; Kummer tower has Wang sequence.
Poincaré lemma: gamma minus one on divided power envelopes of root systems.
```

**Imports**  [`Lib.PadicComparison.Crystalline.CrystallineEtale`](Lib.PadicComparison.md#libpadiccomparisoncrystallinecrystallineetale)

**Used by**  [`Lib.PadicComparison.Crystalline.CrystallineClasses`](Lib.PadicComparison.md#libpadiccomparisoncrystallinecrystallineclasses)

## Lib.PadicComparison.Crystalline.CrystallineClasses

[Source](../../GRH/src/Lib/PadicComparison/Crystalline/CrystallineClasses.lean) · 160 lines in the indexed edition

```text
Known result: Crystalline comparison, which says that p-adic étale cohomology with good
reduction is crystalline. Only crystallinity is proved here, with no filtration and no
identification with crystalline cohomology. The invariants come from p-complete torsion-free rings
modulo elements with divided powers, and they are compared on toric towers one coordinate at a time.
Source: Bhatt, Morrow, Scholze, Integral p-adic Hodge theory, 2018, Publ. IHÉS 128, Thm 1.1(i)
(first: Faltings, Crystalline cohomology and p-adic Galois representations, 1989); for the site,
Bhatt, Prismatic F-gauges, 2022, Rem. 2.5.12; for the line lemma, Andreatta–Brinon, Acyclicité
géométrique de B_cris relatif, 2013, Comment. Math. Helv. 88.

This file: Crystalline comparison on charts étale over tori, by adjoining roots of coordinates.
Čech–Alexander flat base change; crystalline classes span period-ring cohomology.
```

**Imports**  [`Lib.PadicComparison.ToricTower.CrystallineLines`](Lib.PadicComparison.md#libpadiccomparisontorictowercrystallinelines)

**Used by**  [`Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology`](Lib.PadicComparison.md#libpadiccomparisoncrystallinefrobeniuscrystallinecohomology)

## Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology

[Source](../../GRH/src/Lib/PadicComparison/CrystallineFrobenius/CrystallineCohomology.lean) · 294 lines in the indexed edition

```text
Known result: The congruence relation for the crystalline Frobenius. In the literature,
characteristic polynomials are compared through cycle classes. Here a relation among Frobenius
twists of maps, given on points of the special fibre, is carried directly to a relation among
operators on crystalline invariants. Source: Scholl, Motives for modular forms, 1990, Invent. Math.
100, §4.2.3, through Katz–Messing, Some consequences of the Riemann hypothesis for varieties over
finite fields, 1974, Invent. Math. 23, Thm 2(2); for a ramified base, Berthelot–Ogus, F-isocrystals
and de Rham cohomology I, 1983, Invent. Math. 72.

Known result: For smooth proper reduction, ℓ-adic cohomology is unramified and Frobenius relations
pass to it. Here, over the valuation ring of a place, a relation among Frobenius-twisted maps that
holds at every geometric point of the special fibre holds on ℓ-adic cohomology. In particular,
inertia acts trivially. Source: Stacks project, Tags 0GKD (SGA4 XVI 2.2) and 03SN (SGA5 XV);
Deligne, Formes modulaires et représentations ℓ-adiques, Sém. Bourbaki 355 (1969).

Known result: The primitive comparison theorem and the period isomorphism. The version here is for
constant coefficients and smooth proper algebraic varieties, with cohomology on test rings and the
maximal ideal put into the coefficients. It is deduced from the duality comparison on products of
projective lines, without almost finiteness. Source: P. Scholze, p-adic Hodge theory for
rigid-analytic varieties, Forum Math. Pi 1 (2013), Thm 1.3 and 5.1; for the method, B. Zavyalov,
Poincaré duality in abstract 6-functor formalisms, arXiv 2301.03821, Thm 3.3.3 and Appl. 1.3.4;
Li–Reinecke–Zavyalov, arXiv 2410.08200, §6.4.

Known result: Finiteness and Galois continuity of p-adic étale cohomology. The version here is for
smooth proper varieties over an algebraic closure of Q and constant coefficients, with integral
coefficients defined as Witt vectors of the mod p functions. Finiteness is lifted from finiteness
modulo p, which comes with the primitive comparison. Source: SGA 4, Exp. XIV (Artin), finiteness for
proper morphisms; Scholze 2013 Thm 1.1; by duality, Zavyalov arXiv 2301.03821 Appl. 1.3.4.

This file: p-adic etale cohomology of smooth proper varieties is finite with continuous Galois
action. Natural Galois-equivariant period map, bijective for smooth proper varieties. Frobenius
relations on special-fibre points pass to l-adic cohomology; inertia acts trivially. p-adic
cohomology is crystalline and its Frobenius satisfies the congruence relation.
```

**Imports**  [`Lib.PadicComparison.Primitive.PrimitiveComparison`](Lib.PadicComparison.md#libpadiccomparisonprimitiveprimitivecomparison), [`Lib.PadicComparison.HodgeTate.GaloisWeight`](Lib.PadicComparison.md#libpadiccomparisonhodgetategaloisweight), [`Lib.PadicComparison.CrystallineFrobenius.DenseRelation`](Lib.PadicComparison.md#libpadiccomparisoncrystallinefrobeniusdenserelation), [`Lib.PadicHodge.Crystalline.RegularityFrobenius`](Lib.PadicHodge.md#libpadichodgecrystallineregularityfrobenius), [`Lib.PadicComparison.Crystalline.CrystallineClasses`](Lib.PadicComparison.md#libpadiccomparisoncrystallinecrystallineclasses)

**Used by**  [`Lib.PadicComparison.HodgeTate.HodgeTateVectors`](Lib.PadicComparison.md#libpadiccomparisonhodgetatehodgetatevectors)

## Lib.PadicComparison.HodgeTate.HodgeTateVectors

[Source](../../GRH/src/Lib/PadicComparison/HodgeTate/HodgeTateVectors.lean) · 47 lines in the indexed edition

```text
Known result: The Hodge–Tate map from Hodge cohomology to p-adic étale cohomology. Only the
natural multiplicative map into the part of weight h is built here, from the torsor of lifts modulo
the square of the kernel of Fontaine's map. Bijectivity is not proved. Source: Scholze, p-adic Hodge
theory for rigid-analytic varieties, Forum Math. Pi 1 (2013), Cor. 1.8; construction as in Bhatt,
The Hodge–Tate decomposition via perfectoid spaces, Arizona Winter School 2017, §3.4.

This file: Hodge classes map naturally to vectors of Hodge–Tate weight h in étale cohomology.
```

**Imports**  [`Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology`](Lib.PadicComparison.md#libpadiccomparisoncrystallinefrobeniuscrystallinecohomology)

**Used by**  [`Lib.Cohomology.PointClass.GaloisRep`](Lib.Cohomology.md#libcohomologypointclassgaloisrep)
