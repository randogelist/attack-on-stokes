# Lib.Shimura

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## Lib.Shimura.Uniformisation.LieExponential

[Source](../../GRH/src/Lib/Shimura/Uniformisation/LieExponential.lean) · 270 lines in the indexed edition

```text
Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Theta functions on complex tori, Riemann form, semicharacters, Heisenberg translations,
basic API. Exponential map of a compact commutative complex Lie group has lattice kernel.
```

**Imports**  [`Lib.General.Analysis.HolomorphicIntegral`](Lib.General.md#libgeneralanalysisholomorphicintegral)

**Used by**  [`Lib.Shimura.ComplexTheta.CanonicalMultiplier`](Lib.Shimura.md#libshimuracomplexthetacanonicalmultiplier), [`Lib.Shimura.ComplexTheta.ThetaDimension`](Lib.Shimura.md#libshimuracomplexthetathetadimension)

## Lib.Shimura.ComplexTheta.CanonicalMultiplier

[Source](../../GRH/src/Lib/Shimura/ComplexTheta/CanonicalMultiplier.lean) · 53 lines in the indexed edition

```text
Part of: Frobenius' dimension formula and irreducibility of the theta group (known result; see
Lib.Shimura.ComplexTheta.ThetaDimension).

This file: Canonical semicharacter from an endomorphism b with b + b* = 1 for the Riemann form;
normalised translations and their cocycle.
```

**Imports**  [`Lib.Shimura.Uniformisation.LieExponential`](Lib.Shimura.md#libshimurauniformisationlieexponential)

**Used by**  [`Lib.CM.Sigma.CurveTheta`](Lib.CM.md#libcmsigmacurvetheta), [`Lib.Shimura.Uniformisation.ModuliPoint`](Lib.Shimura.md#libshimurauniformisationmodulipoint), [`Lib.Shimura.Uniformisation.HolomorphicFamily`](Lib.Shimura.md#libshimurauniformisationholomorphicfamily)

## Lib.Shimura.ComplexTheta.ThetaDimension

[Source](../../GRH/src/Lib/Shimura/ComplexTheta/ThetaDimension.lean) · 211 lines in the indexed edition

```text
Known result: Frobenius' dimension formula and irreducibility of the theta group. The form here
is basis-free and says that the square of the dimension is the index of the lattice in its dual. It
is proved together with irreducibility from a theta kernel on the torus, with no symplectic basis,
and the orthogonality relation and absence of base points follow. Source: G. Frobenius, Über die
Grundlagen der Theorie der Jacobischen Functionen, Crelle 97 (1884); Birkenhake–Lange, Complex
Abelian Varieties, 3.2.7, 4.1.5, 6.4; survey of proofs in D. Bump, A. Pekker, Proc. AMS 130 (2002)
3473–3481.

This file: Theta series converge; Frobenius dimension formula, irreducibility and Schur's lemma for
the theta group.
```

**Imports**  [`Lib.Adelic.Adeles.AdditiveCharDefs`](Lib.Adelic.md#libadelicadelesadditivechardefs), [`Lib.Shimura.Uniformisation.LieExponential`](Lib.Shimura.md#libshimurauniformisationlieexponential), [`Lib.General.Analysis.FundamentalDomain`](Lib.General.md#libgeneralanalysisfundamentaldomain)

**Used by**  [`Lib.CM.Sigma.SigmaFunction`](Lib.CM.md#libcmsigmasigmafunction)

## Lib.Shimura.GoodReduction.ThetaOrthogonality

[Source](../../GRH/src/Lib/Shimura/GoodReduction/ThetaOrthogonality.lean) · 245 lines in the indexed edition

```text
Part of: Good reduction of unitary PEL abelian varieties, in analytic form (no toric
degeneration) (known result; see Lib.Shimura.GoodReduction.ArcReduction).

This file: Valuations of theta values at torsion points, sup norm, boundedness, peak-shifting
defects. Orthogonality of translates of theta functions; stable integral lattices are
proportional.
```

**Imports**  [`Lib.CM.Sigma.SigmaFunction`](Lib.CM.md#libcmsigmasigmafunction)

**Used by**  [`Lib.Weil.Construction.FockThetaFunctions`](Lib.Weil.md#libweilconstructionfockthetafunctions), [`Lib.Shimura.Uniformisation.ThetaCoords`](Lib.Shimura.md#libshimurauniformisationthetacoords), [`Lib.Shimura.ThetaNormality.NormalGeneration`](Lib.Shimura.md#libshimurathetanormalitynormalgeneration), [`Lib.Shimura.GoodReduction.HermitianAction`](Lib.Shimura.md#libshimuragoodreductionhermitianaction)

## Lib.Shimura.Uniformisation.Frames

[Source](../../GRH/src/Lib/Shimura/Uniformisation/Frames.lean) · 105 lines in the indexed edition

```text
Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Adelic unitary similitude group, torsion module, frames of hermitian forms, reflections,
signatures.
```

**Imports**  [`Lib.Adelic.Adeles.AdeleIdempotent`](Lib.Adelic.md#libadelicadelesadeleidempotent), [`Lib.General.LinearAlgebra.ValuedMatrix`](Lib.General.md#libgenerallinearalgebravaluedmatrix)

**Used by**  [`Lib.Shimura.Uniformisation.ModuliPoint`](Lib.Shimura.md#libshimurauniformisationmodulipoint), [`Lib.Shimura.HeckeTower.GroupRingOperators`](Lib.Shimura.md#libshimurahecketowergroupringoperators), [`Lib.Shimura.IntegralModel.GroupBaseChange`](Lib.Shimura.md#libshimuraintegralmodelgroupbasechange)

## Lib.Shimura.Uniformisation.ModuliPoint

[Source](../../GRH/src/Lib/Shimura/Uniformisation/ModuliPoint.lean) · 102 lines in the indexed edition

```text
Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

Set-up used by: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class
number.

This file: Finite adelic vectors modulo integral ones give the torsion module (E/O)^n. Complex
points of the unitary Shimura datum, lattices, periods, polarised tori, isomorphisms.
```

**Imports**  [`Lib.Shimura.ComplexTheta.CanonicalMultiplier`](Lib.Shimura.md#libshimuracomplexthetacanonicalmultiplier), [`Lib.Shimura.Uniformisation.Frames`](Lib.Shimura.md#libshimurauniformisationframes)

**Used by**  [`Lib.Shimura.Uniformisation.PeriodLattice`](Lib.Shimura.md#libshimurauniformisationperiodlattice)

## Lib.Shimura.Uniformisation.PeriodLattice

[Source](../../GRH/src/Lib/Shimura/Uniformisation/PeriodLattice.lean) · 69 lines in the indexed edition

```text
Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Adelic frames give full lattices in (E⊗R)^n; density and compatibility lemmas.
```

**Imports**  [`Lib.Shimura.Uniformisation.ModuliPoint`](Lib.Shimura.md#libshimurauniformisationmodulipoint), [`Lib.Adelic.Adeles.MatrixApprox`](Lib.Adelic.md#libadelicadelesmatrixapprox), [`Lib.Adelic.Unitary.SpaceBasic`](Lib.Adelic.md#libadelicunitaryspacebasic)

**Used by**  [`Lib.Weil.Construction.FockThetaFunctions`](Lib.Weil.md#libweilconstructionfockthetafunctions), [`Lib.Shimura.AbelianScheme.ThetaFamily`](Lib.Shimura.md#libshimuraabelianschemethetafamily), [`Lib.General.NumberTheory.FundamentalDomains`](Lib.General.md#libgeneralnumbertheoryfundamentaldomains)

## Lib.Shimura.HeckeTower.GroupRingOperators

[Source](../../GRH/src/Lib/Shimura/HeckeTower/GroupRingOperators.lean) · 47 lines in the indexed edition

```text
Part of: Hecke algebra of a pair and its action by correspondences on the base of a tower (known
result; see Lib.Shimura.HeckeTower.WildType).

This file: spans in the group ring k[G]; elements sending K-fixed vectors to eigenvectors.
```

**Imports**  [`Lib.Shimura.Uniformisation.Frames`](Lib.Shimura.md#libshimurauniformisationframes), [`Lib.Weil.Unramified.SphericalHecke`](Lib.Weil.md#libweilunramifiedsphericalhecke)

**Used by**  [`Lib.Shimura.TraceFormula.TraceFormula`](Lib.Shimura.md#libshimuratraceformulatraceformula)

## Lib.Shimura.TraceFormula.TraceFormula

[Source](../../GRH/src/Lib/Shimura/TraceFormula/TraceFormula.lean) · 32 lines in the indexed edition

```text
Part of: Simple trace formula: Hecke trace on a definite group; non-elliptic terms vanish (known
result; see Lib.Shimura.TraceFormula.MarkedEqDefinite).

This file: Trace of a (twisted) Hecke operator on algebraic forms as sum over representatives.
```

**Imports**  [`Lib.Shimura.HeckeTower.GroupRingOperators`](Lib.Shimura.md#libshimurahecketowergroupringoperators)

**Used by**  [`Lib.Shimura.IntegralModel.NeatLevel`](Lib.Shimura.md#libshimuraintegralmodelneatlevel)

## Lib.Shimura.IntegralModel.NeatLevel

[Source](../../GRH/src/Lib/Shimura/IntegralModel/NeatLevel.lean) · 338 lines in the indexed edition

```text
Part of: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation
(known result; see Lib.Shimura.IntegralModel.ModelExistence).

Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number (known
result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Marked triples, orbital counts, local embeddings, Hecke operators at split places, local
terms. Frames determine forms, automorphisms are similitudes, levels of large norm are neat.
```

**Imports**  [`Lib.General.NumberTheory.QuadFieldSplitting`](Lib.General.md#libgeneralnumbertheoryquadfieldsplitting), [`Lib.Adelic.Adeles.OneSidedPoisson`](Lib.Adelic.md#libadelicadelesonesidedpoisson), [`Lib.Adelic.Adeles.NormAbsValue`](Lib.Adelic.md#libadelicadelesnormabsvalue), [`Lib.Shimura.TraceFormula.TraceFormula`](Lib.Shimura.md#libshimuratraceformulatraceformula), [`Lib.Adelic.Reduction.MahlerForms`](Lib.Adelic.md#libadelicreductionmahlerforms)

**Used by**  [`New.Data.ChosenPlaceLevels`](New.Data.md#newdatachosenplacelevels), [`Lib.Weil.CompactLift.RallisFormula`](Lib.Weil.md#libweilcompactliftrallisformula), [`Lib.LocalGL.TraceFormula.ChangingSigns`](Lib.LocalGL.md#liblocalgltraceformulachangingsigns), [`New.Filling.NearTerms`](New.Filling.md#newfillingnearterms), [`Lib.GaloisRep.Main.HeckeOperatorOfFunction`](Lib.GaloisRep.md#libgaloisrepmainheckeoperatoroffunction), [`Lib.Shimura.Uniformisation.RiemannFormAdelic`](Lib.Shimura.md#libshimurauniformisationriemannformadelic)

## Lib.Shimura.ThetaModuli.CutOutIdeals

[Source](../../GRH/src/Lib/Shimura/ThetaModuli/CutOutIdeals.lean) · 121 lines in the indexed edition

```text
Part of: Moduli of abelian varieties by theta values (theta-null embedding, universal family)
(known result; see Lib.Shimura.ThetaModuli.UniversalFamily).

This file: Flatness over a local ring from constant Hilbert ranks, by standard monomials and
determinants.
```

**Imports**  [`Lib.General.LinearAlgebra.CommonEigenvectors`](Lib.General.md#libgenerallinearalgebracommoneigenvectors)

**Used by**  [`Lib.Shimura.IntegralModel.GroupBaseChange`](Lib.Shimura.md#libshimuraintegralmodelgroupbasechange)

## Lib.Shimura.AbelianScheme.KernelRing

[Source](../../GRH/src/Lib/Shimura/AbelianScheme/KernelRing.lean) · 155 lines in the indexed edition

```text
Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion
(known result; see Lib.Shimura.AbelianScheme.ThetaFamily).

This file: Abelian schemes with ring action, translations, Picard pairing, parallelogram law:
definitions. Spec of algebras as schemes over a ring; full faithfulness. Kernel of a finite
homomorphism is the spectrum of a finite algebra.
```

**Imports**  [`Lib.General.Geometry.TensorPowers`](Lib.General.md#libgeneralgeometrytensorpowers)

**Used by**  [`Lib.Shimura.IntegralModel.GroupBaseChange`](Lib.Shimura.md#libshimuraintegralmodelgroupbasechange), [`Lib.General.Geometry.ConstantFunctions`](Lib.General.md#libgeneralgeometryconstantfunctions)

## Lib.Shimura.IntegralModel.GroupBaseChange

[Source](../../GRH/src/Lib/Shimura/IntegralModel/GroupBaseChange.lean) · 117 lines in the indexed edition

```text
Part of: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation
(known result; see Lib.Shimura.IntegralModel.ModelExistence).

Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
result; see Lib.Shimura.AbelianScheme.ThetaFamily).

This file: PEL datum with theta group, Lagrangian and padding; good primes; class identities. Base
change of group schemes with ring action: points, sections, homomorphisms.
```

**Imports**  [`Lib.Shimura.Uniformisation.Frames`](Lib.Shimura.md#libshimurauniformisationframes), [`Lib.Shimura.ThetaModuli.CutOutIdeals`](Lib.Shimura.md#libshimurathetamodulicutoutideals), [`Lib.Shimura.AbelianScheme.KernelRing`](Lib.Shimura.md#libshimuraabelianschemekernelring), [`Lib.Adelic.Adeles.AdditiveCharBasic`](Lib.Adelic.md#libadelicadelesadditivecharbasic)

**Used by**  [`Lib.Shimura.AbelianScheme.TangentCoords`](Lib.Shimura.md#libshimuraabelianschemetangentcoords), [`Lib.Shimura.ThetaGroup.SectionLifts`](Lib.Shimura.md#libshimurathetagroupsectionlifts)

## Lib.Shimura.AbelianScheme.TangentCoords

[Source](../../GRH/src/Lib/Shimura/AbelianScheme/TangentCoords.lean) · 179 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
result; see Lib.Shimura.AbelianScheme.ThetaFamily).

This file: Lie algebra via étale charts and square-zero extensions; action matrices; signature
condition.
```

**Imports**  [`Lib.Shimura.IntegralModel.GroupBaseChange`](Lib.Shimura.md#libshimuraintegralmodelgroupbasechange)

**Used by**  [`Lib.Shimura.Uniformisation.HolomorphicFamily`](Lib.Shimura.md#libshimurauniformisationholomorphicfamily)

## Lib.Shimura.Uniformisation.HolomorphicFamily

[Source](../../GRH/src/Lib/Shimura/Uniformisation/HolomorphicFamily.lean) · 272 lines in the indexed edition

```text
Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Valuation rings of ℂ, holomorphic families of points, jets, uniformisations, theta
coordinates. Holomorphic maps into complex points of schemes: criteria, jets, tangent vectors.
```

**Imports**  [`Lib.Shimura.ComplexTheta.CanonicalMultiplier`](Lib.Shimura.md#libshimuracomplexthetacanonicalmultiplier), [`Lib.Shimura.AbelianScheme.TangentCoords`](Lib.Shimura.md#libshimuraabelianschemetangentcoords)

**Used by**  [`Lib.General.Geometry.SeparatingPoints`](Lib.General.md#libgeneralgeometryseparatingpoints)

## Lib.Shimura.AbelianScheme.Specialisation

[Source](../../GRH/src/Lib/Shimura/AbelianScheme/Specialisation.lean) · 66 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
result; see Lib.Shimura.AbelianScheme.ThetaFamily).

This file: Geometric points in locally closed sets; homogeneity and dimension of group schemes.
Properties at geometric specialisations; flat maps are injective on stalks.
```

**Imports**  [`Lib.General.Geometry.SeparatingPoints`](Lib.General.md#libgeneralgeometryseparatingpoints)

**Used by**  [`Lib.Shimura.ThetaGroup.ThetaStructure`](Lib.Shimura.md#libshimurathetagroupthetastructure), [`Lib.PadicComparison.CrystallineFrobenius.DenseRelation`](Lib.PadicComparison.md#libpadiccomparisoncrystallinefrobeniusdenserelation)

## Lib.Shimura.ThetaGroup.SectionLifts

[Source](../../GRH/src/Lib/Shimura/ThetaGroup/SectionLifts.lean) · 178 lines in the indexed edition

```text
Part of: Theta group of an ample line bundle: span of sections, K(L), symmetric theta structures
(known result; see Lib.Shimura.ThetaGroup.RigidFibres).

Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
result; see Lib.Shimura.AbelianScheme.ThetaFamily).

This file: Quasi-finiteness from ample pull-backs; identities for the pairing: ⟨x+y, z⟩ + ⟨x−y, z⟩ =
2⟨x, z⟩, ⟨mx, y⟩ = m⟨x, y⟩ for natural m, symmetry, and compatibility with additive maps; [m]*L =
L^(m²). Maps on
sections induced by isomorphisms of pulled-back line bundles; composition, uniqueness.
```

**Imports**  [`Lib.Cohomology.Etale.TestRings`](Lib.Cohomology.md#libcohomologyetaletestrings), [`Lib.General.Geometry.ConstantFunctions`](Lib.General.md#libgeneralgeometryconstantfunctions), [`Lib.Shimura.IntegralModel.GroupBaseChange`](Lib.Shimura.md#libshimuraintegralmodelgroupbasechange)

**Used by**  [`Lib.Shimura.ThetaGroup.ThetaStructure`](Lib.Shimura.md#libshimurathetagroupthetastructure)

## Lib.Shimura.ThetaGroup.ThetaStructure

[Source](../../GRH/src/Lib/Shimura/ThetaGroup/ThetaStructure.lean) · 86 lines in the indexed edition

```text
Part of: Theta group of an ample line bundle: span of sections, K(L), symmetric theta structures
(known result; see Lib.Shimura.ThetaGroup.RigidFibres).

This file: Symmetric theta coordinates are unique; K(L) is killed by the order of the index set.
```

**Imports**  [`Lib.Shimura.AbelianScheme.Specialisation`](Lib.Shimura.md#libshimuraabelianschemespecialisation), [`Lib.Shimura.ThetaGroup.SectionLifts`](Lib.Shimura.md#libshimurathetagroupsectionlifts)

**Used by**  [`Lib.Shimura.Uniformisation.UniformisationExists`](Lib.Shimura.md#libshimurauniformisationuniformisationexists), [`Lib.General.Geometry.SerreSaturation`](Lib.General.md#libgeneralgeometryserresaturation)

## Lib.Shimura.Uniformisation.UniformisationExists

[Source](../../GRH/src/Lib/Shimura/Uniformisation/UniformisationExists.lean) · 203 lines in the indexed edition

```text
Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
result; see Lib.Shimura.AbelianScheme.ThetaFamily).

This file: Smooth is geometrically reduced; an abelian scheme over an algebraically closed field is
integral. Torsion section of
invertible order vanishing somewhere vanishes (unramified torsion). Rigidified line bundles descend
along fpqc covers; pairing identities descend along isogenies. A complex abelian variety is a
complex torus: charts, compactness, uniformisation.
```

**Imports**  [`Lib.Shimura.ThetaGroup.ThetaStructure`](Lib.Shimura.md#libshimurathetagroupthetastructure)

**Used by**  [`Lib.Shimura.AbelianScheme.ThetaFamily`](Lib.Shimura.md#libshimuraabelianschemethetafamily), [`Lib.Shimura.ThetaModuli.FlatClosure`](Lib.Shimura.md#libshimurathetamoduliflatclosure)

## Lib.Shimura.AbelianScheme.ThetaFamily

[Source](../../GRH/src/Lib/Shimura/AbelianScheme/ThetaFamily.lean) · 301 lines in the indexed edition

```text
Known result: Abelian schemes (isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified
torsion). Here abelian scheme means smooth, proper and divisible, over any local ring. The
parallelogram law is a hypothesis in place of the theorem of the cube, and quasi-finiteness is read
from a projective embedding. Source: B. Edixhoven, G. van der Geer, B. Moonen, Abelian Varieties
(draft), (5.1)–(5.2) and ch. IV §3; The Stacks project, Section 0BF9; EGA IV and S. Bosch, W.
Lütkebohmert, M. Raynaud, Néron Models (1990) 7.3, 8.1.

Part of: Moduli of abelian varieties by theta values (theta-null embedding, universal family) (known
result; see Lib.Shimura.ThetaModuli.UniversalFamily).

This file: Isogenies are finite flat; homomorphisms killing the kernel factor through them.
Uniqueness of linear lifts, lattice index as determinant norm, number of torsion points.
Theta-embedded PEL families, their objects, pull-backs, full level structures, logarithm along a
line.
```

**Imports**  [`Lib.Shimura.Uniformisation.PeriodLattice`](Lib.Shimura.md#libshimurauniformisationperiodlattice), [`Lib.Shimura.Uniformisation.UniformisationExists`](Lib.Shimura.md#libshimurauniformisationuniformisationexists)

**Used by**  [`Lib.Shimura.Uniformisation.ThetaCoords`](Lib.Shimura.md#libshimurauniformisationthetacoords), [`Lib.Shimura.Uniformisation.RiemannFormAdelic`](Lib.Shimura.md#libshimurauniformisationriemannformadelic), [`Lib.Shimura.Uniformisation.AppellHumbert`](Lib.Shimura.md#libshimurauniformisationappellhumbert), [`Lib.Shimura.GoodReduction.HermitianAction`](Lib.Shimura.md#libshimuragoodreductionhermitianaction)

## Lib.Shimura.Uniformisation.ThetaCoords

[Source](../../GRH/src/Lib/Shimura/Uniformisation/ThetaCoords.lean) · 136 lines in the indexed edition

```text
Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Rigid objects: theta coordinates span sections; theta law over local rings.
Multiplication by nonzero a is an isogeny; counting torsion points over C. Line bundles with theta
coordinates: pull-back, product, translation, uniqueness in Appell-Humbert.
```

**Imports**  [`Lib.Shimura.GoodReduction.ThetaOrthogonality`](Lib.Shimura.md#libshimuragoodreductionthetaorthogonality), [`Lib.Shimura.AbelianScheme.ThetaFamily`](Lib.Shimura.md#libshimuraabelianschemethetafamily)

**Used by**  [`Lib.Shimura.ThetaGroup.ComplexComparison`](Lib.Shimura.md#libshimurathetagroupcomplexcomparison)

## Lib.Shimura.ThetaGroup.ComplexComparison

[Source](../../GRH/src/Lib/Shimura/ThetaGroup/ComplexComparison.lean) · 85 lines in the indexed edition

```text
Part of: Theta group of an ample line bundle: span of sections, K(L), symmetric theta structures
(known result; see Lib.Shimura.ThetaGroup.RigidFibres).

Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number (known
result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Sections over a valuation ring as theta functions; lifted translations, commutators,
orbit lattices.
```

**Imports**  [`Lib.Shimura.Uniformisation.ThetaCoords`](Lib.Shimura.md#libshimurauniformisationthetacoords)

**Used by**  [`Lib.Shimura.CongruenceRelation.KernelReduction`](Lib.Shimura.md#libshimuracongruencerelationkernelreduction), [`Lib.Shimura.Extension.ArcExtension`](Lib.Shimura.md#libshimuraextensionarcextension)

## Lib.Shimura.CongruenceRelation.KernelReduction

[Source](../../GRH/src/Lib/Shimura/CongruenceRelation/KernelReduction.lean) · 218 lines in the indexed edition

```text
Part of: Eichler–Shimura congruence relation for GU(1,n−1) at a split place: the pointwise step
(known result; see Lib.Shimura.CongruenceRelation.CongruenceStep).

Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
result; see Lib.Shimura.AbelianScheme.ThetaFamily).

This file: Cartier's theorem; finite flat kernel is closure of its generic points. Arithmetic
consequences of a good prime: characteristic, uniformiser, coprimality. Reduced isogeny kernels on
one-dimensional torsion are cut by powers of one parameter.
```

**Imports**  [`Lib.Shimura.ThetaGroup.ComplexComparison`](Lib.Shimura.md#libshimurathetagroupcomplexcomparison)

**Used by**  [`Lib.Shimura.Deformation.DrinfeldLifting`](Lib.Shimura.md#libshimuradeformationdrinfeldlifting)

## Lib.Shimura.Deformation.DrinfeldLifting

[Source](../../GRH/src/Lib/Shimura/Deformation/DrinfeldLifting.lean) · 178 lines in the indexed edition

```text
Part of: Deformations of the PEL object have at most n-1 parameters (known result; see
Lib.Shimura.Deformation.TangentBound).

This file: Linear functions on w-torsion with zero differential span at most n-1 dimensions.
Absolute Frobenius of a scheme; pull-back of line bundles is a power. Drinfeld's lifting lemma for
first-order deformations of the abelian object.
```

**Imports**  [`Lib.Shimura.CongruenceRelation.KernelReduction`](Lib.Shimura.md#libshimuracongruencerelationkernelreduction)

**Used by**  [`Lib.General.Geometry.Lefschetz`](Lib.General.md#libgeneralgeometrylefschetz), [`Lib.Shimura.Uniformisation.LiftedIsogenies`](Lib.Shimura.md#libshimurauniformisationliftedisogenies)

## Lib.Shimura.Uniformisation.RiemannFormAdelic

[Source](../../GRH/src/Lib/Shimura/Uniformisation/RiemannFormAdelic.lean) · 113 lines in the indexed edition

```text
Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

Part of: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation (known
result; see Lib.Shimura.IntegralModel.ModelExistence).

This file: Ball and fibre spaces; E⊗R acts complex-linearly through a period map. `Model`: an
integral tower of Kuga–Sato varieties with covers and Hecke legs. Riemann form on rational vectors
as a trace and via the adelic character.
```

**Imports**  [`Lib.General.Geometry.LocalTerms`](Lib.General.md#libgeneralgeometrylocalterms), [`Lib.Shimura.AbelianScheme.ThetaFamily`](Lib.Shimura.md#libshimuraabelianschemethetafamily), [`Lib.Shimura.IntegralModel.NeatLevel`](Lib.Shimura.md#libshimuraintegralmodelneatlevel)

**Used by**  [`Lib.Shimura.HeckeTower.WildType`](Lib.Shimura.md#libshimurahecketowerwildtype), [`Lib.Shimura.ThetaModuli.ThetaTorus`](Lib.Shimura.md#libshimurathetamodulithetatorus)

## Lib.Shimura.HeckeTower.WildType

[Source](../../GRH/src/Lib/Shimura/HeckeTower/WildType.lean) · 246 lines in the indexed edition

```text
Known result: Hecke algebra of a pair and its action by correspondences on the base of a tower.
Here only a semigroup acts, and only far enough up the tower. The algebra is a subalgebra of the
group ring, and the cohomology theory is any linear functor for which the base is the invariants of
each cover. Source: Shimura, Introduction to the arithmetic theory of automorphic functions, 1971,
ch. 3 and 7–8.

Part of: Density of algebraic vectors, congruences to supercuspidal types; limits of eigensystems
(known result; see Lib.GaloisRep.WeightCongruence.WeightCongruence).

This file: Local GL_n at split places, spherical Hecke elements, commuting operators on base
cohomology. Existence of a wild supercuspidal-type character; principal level inside an open
subgroup.
```

**Imports**  [`Lib.Shimura.Uniformisation.RiemannFormAdelic`](Lib.Shimura.md#libshimurauniformisationriemannformadelic)

**Used by**  [`Lib.Shimura.TraceFormula.MarkedEqDefinite`](Lib.Shimura.md#libshimuratraceformulamarkedeqdefinite), [`Lib.GaloisRep.Main.SplitPlaceCount`](Lib.GaloisRep.md#libgaloisrepmainsplitplacecount)

## Lib.Shimura.Transfer.MarkedPairs

[Source](../../GRH/src/Lib/Shimura/Transfer/MarkedPairs.lean) · 57 lines in the indexed edition

```text
Part of: Transfer of eigensystems between inner forms of a unitary group differing at a real
place (known result; see Lib.Shimura.Transfer.PELDataExistence).

This file: Conjugation invariance of the count; reflections commuting with a regular matrix.
```

**Imports**  [`Lib.GaloisRep.Pseudocharacter.FibreSum`](Lib.GaloisRep.md#libgaloisreppseudocharacterfibresum), [`Lib.LocalGL.TraceFormula.ChangingSigns`](Lib.LocalGL.md#liblocalgltraceformulachangingsigns)

**Used by**  [`Lib.Shimura.TraceFormula.MarkedEqDefinite`](Lib.Shimura.md#libshimuratraceformulamarkedeqdefinite), [`Lib.Shimura.TraceFormula.DefiniteTrace`](Lib.Shimura.md#libshimuratraceformuladefinitetrace), [`Lib.Shimura.Uniformisation.BallModel`](Lib.Shimura.md#libshimurauniformisationballmodel)

## Lib.Shimura.TraceFormula.MarkedEqDefinite

[Source](../../GRH/src/Lib/Shimura/TraceFormula/MarkedEqDefinite.lean) · 113 lines in the indexed edition

```text
Known result: the simple trace formula, with the Hecke trace on a definite group and the
vanishing of non-elliptic terms. Here the group is a definite unitary similitude group, the level is
neat, and finite sums over cosets replace Haar integrals. Non-elliptic terms cancel for a regular
test function with a cuspidal type at one split place (n odd), and such a function not killing a
given vector exists. Source: Dummigan, A simple trace formula for algebraic modular forms, Exp.
Math. 22 (2013); Arthur and Clozel, Simple algebras, base change and the advanced theory of the
trace formula (1989), ch. 1 §2, after Deligne and Kazhdan.

This file: Non-elliptic terms vanish for a cuspidal type, so marked and definite counts agree.
```

**Imports**  [`Lib.Shimura.HeckeTower.WildType`](Lib.Shimura.md#libshimurahecketowerwildtype), [`Lib.Shimura.Transfer.MarkedPairs`](Lib.Shimura.md#libshimuratransfermarkedpairs)

**Used by**  [`Lib.General.Geometry.Lefschetz`](Lib.General.md#libgeneralgeometrylefschetz)

## Lib.Shimura.TraceFormula.DefiniteTrace

[Source](../../GRH/src/Lib/Shimura/TraceFormula/DefiniteTrace.lean) · 58 lines in the indexed edition

```text
Part of: Simple trace formula: Hecke trace on a definite group; non-elliptic terms vanish (known
result; see Lib.Shimura.TraceFormula.MarkedEqDefinite).

This file: Trace of a Hecke operator on definite algebraic modular forms as orbital sum.
```

**Imports**  [`Lib.Shimura.Transfer.MarkedPairs`](Lib.Shimura.md#libshimuratransfermarkedpairs)

**Used by**  [`Lib.DiscreteSeries.Character.WeylTrace`](Lib.DiscreteSeries.md#libdiscreteseriescharacterweyltrace)

## Lib.Shimura.Transfer.PELDataExistence

[Source](../../GRH/src/Lib/Shimura/Transfer/PELDataExistence.lean) · 306 lines in the indexed edition

```text
Known result: Transfer of eigensystems between inner forms of a unitary group differing at a
real place. It is shown here only that the Hecke eigensystem of a definite form occurs, in each
Hodge weight, on the variety for signature (1, n-1), for n odd and with a cuspidal type at one split
place. The proof compares two finite counts, without stabilisation. Source: Harris and Labesse,
Conditional base change for unitary groups, Asian J. Math. 8 (2004), Thm 2.1.2; Labesse, Changement
de base CM et séries discrètes (2011), Thm 5.4; count as in Goresky and MacPherson, The topological
trace formula (2003), and Shimura, On the trace formula for Hecke operators, Acta Math. 132 (1974).

Part of: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation (known
result; see Lib.Shimura.IntegralModel.ModelExistence).

Part of: Simple trace formula: Hecke trace on a definite group; non-elliptic terms vanish (known
result; see Lib.Shimura.TraceFormula.MarkedEqDefinite).

This file: Regular test function with cuspidal type that does not kill the given vector. Eigensystem
of a definite form occurs in each Hodge weight for signature (1,n-1). Lagrangians exist; PEL data
with odd theta group, good at the safe places.
```

**Imports**  [`Lib.General.Geometry.Lefschetz`](Lib.General.md#libgeneralgeometrylefschetz), [`Lib.LocalGL.Iwahori.ExponentOfLabel`](Lib.LocalGL.md#liblocalgliwahoriexponentoflabel), [`Lib.GaloisRep.Main.SplitPlaceCount`](Lib.GaloisRep.md#libgaloisrepmainsplitplacecount), [`Lib.DiscreteSeries.Character.WeylTrace`](Lib.DiscreteSeries.md#libdiscreteseriescharacterweyltrace)

**Used by**  [`Lib.GaloisRep.Main.SeedRepresentation`](Lib.GaloisRep.md#libgaloisrepmainseedrepresentation)

## Lib.Shimura.Eigenspace.EigenQuotient

[Source](../../GRH/src/Lib/Shimura/Eigenspace/EigenQuotient.lean) · 100 lines in the indexed edition

```text
Part of: Galois representation cut out of cohomology by a Hecke eigensystem; Eichler-Shimura
(known result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Largest Hecke eigen-quotient of cohomology: existence, continuity, crystallinity, killed
Frobenius, weights.
```

**Imports**  [`Lib.PadicHodge.Comparison.CrystallineLimit`](Lib.PadicHodge.md#libpadichodgecomparisoncrystallinelimit)

**Used by**  [`Lib.Cohomology.PointClass.GaloisRep`](Lib.Cohomology.md#libcohomologypointclassgaloisrep)

## Lib.Shimura.ThetaNormality.NormalGeneration

[Source](../../GRH/src/Lib/Shimura/ThetaNormality/NormalGeneration.lean) · 244 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

Part of: Normal generation of sections on abelian varieties, kept under good reduction (known
result; see Lib.Shimura.ThetaNormality.RiemannRelation).

This file: Every point is centre of a rank-one valuation at a dense complex point. Finite products
of proper schemes over a base are proper. Sup-norm balls of theta functions: powers of balls are
balls, rank of reduction.
```

**Imports**  [`Lib.General.Geometry.ReducedClosure`](Lib.General.md#libgeneralgeometryreducedclosure), [`Lib.Shimura.GoodReduction.ThetaOrthogonality`](Lib.Shimura.md#libshimuragoodreductionthetaorthogonality)

**Used by**  [`Lib.General.Geometry.SerreSaturation`](Lib.General.md#libgeneralgeometryserresaturation), [`Lib.Shimura.ThetaModuli.ThetaTorus`](Lib.Shimura.md#libshimurathetamodulithetatorus)

## Lib.Shimura.Uniformisation.AppellHumbert

[Source](../../GRH/src/Lib/Shimura/Uniformisation/AppellHumbert.lean) · 98 lines in the indexed edition

```text
Known result: complex uniformisation of PEL abelian varieties, Appell–Humbert and finite class
number. Here the signature is (1,n-1) at one place and definite elsewhere. The torus comes from the
exponential of a compact commutative complex Lie group, and Appell–Humbert is proved only for a very
ample class obeying the parallelogram law. Source: J. S. Milne, Introduction to Shimura Varieties
(2005/2017), Theorem 8.17 and Lemma 5.12; R. Kottwitz, Points on some Shimura varieties over finite
fields, J. AMS 5 (1992) §8; G. Shimura, On analytic families of polarized abelian varieties and
automorphic functions, Ann. Math. 78 (1963); A. Borel, Some finiteness properties of adele groups
over number fields, Publ. IHES 16 (1963); D. Mumford, Abelian Varieties §§1–2; L. Breen, Fonctions
thêta et théorème du cube, LNM 980 (1983).
```

**Imports**  [`Lib.Shimura.AbelianScheme.ThetaFamily`](Lib.Shimura.md#libshimuraabelianschemethetafamily), [`Lib.General.Geometry.SerreSaturation`](Lib.General.md#libgeneralgeometryserresaturation)

**Used by**  [`Lib.Shimura.Uniformisation.ModelAlongArc`](Lib.Shimura.md#libshimurauniformisationmodelalongarc)

## Lib.Shimura.ThetaModuli.FlatClosure

[Source](../../GRH/src/Lib/Shimura/ThetaModuli/FlatClosure.lean) · 141 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

Part of: Moduli of abelian varieties by theta values (theta-null embedding, universal family) (known
result; see Lib.Shimura.ThetaModuli.UniversalFamily).

This file: Schematic density of points passes to stalks and to fibre products. Coordinates locally
regular combinations of a linear system form a system of same class. Closure of theta points over
the base is flat with reduced fibres.
```

**Imports**  [`Lib.Shimura.Uniformisation.UniformisationExists`](Lib.Shimura.md#libshimurauniformisationuniformisationexists)

**Used by**  [`Lib.Shimura.ThetaNormality.RiemannRelation`](Lib.Shimura.md#libshimurathetanormalityriemannrelation)

## Lib.Shimura.ThetaModuli.ThetaTorus

[Source](../../GRH/src/Lib/Shimura/ThetaModuli/ThetaTorus.lean) · 307 lines in the indexed edition

```text
Part of: Moduli of abelian varieties by theta values (theta-null embedding, universal family)
(known result; see Lib.Shimura.ThetaModuli.UniversalFamily).

This file: Projective embeddability passes to composites and to closed subschemes of finite
products. A positive Riemann form forces the signature condition on the hermitian form. Canonical
theta coordinates of PEL complex tori and their Heisenberg law.
```

**Imports**  [`Lib.Shimura.ThetaNormality.NormalGeneration`](Lib.Shimura.md#libshimurathetanormalitynormalgeneration), [`Lib.Shimura.Uniformisation.RiemannFormAdelic`](Lib.Shimura.md#libshimurauniformisationriemannformadelic)

**Used by**  [`Lib.Shimura.ThetaNormality.RiemannRelation`](Lib.Shimura.md#libshimurathetanormalityriemannrelation)

## Lib.Shimura.ThetaNormality.RiemannRelation

[Source](../../GRH/src/Lib/Shimura/ThetaNormality/RiemannRelation.lean) · 151 lines in the indexed edition

```text
Known result: Normal generation of sections on abelian varieties, kept under good reduction.
Only degrees that are powers of one integer r are treated here, over a rank-one valuation ring of
the complex numbers. Powers of the sup-norm ball of theta functions are the balls, reduction keeps
the ranks, and no cohomology or vanishing theorem is used. Source: S. Koizumi, Theta relations and
projective normality of abelian varieties, Amer. J. Math. 98 (1976); T. Sekiguchi, J. Math. Soc.
Japan 29 (1977) for characteristic p; G. Kempf, Multiplication over abelian varieties, Amer. J.
Math. 110 (1988).

Known result: Riemann's theta relations. They are stated here in one variable for the theta
coordinates of a PEL torus, with multipliers in the ring of integers of a CM field in place of the
matrix with entries ±1/2. The proof uses Schur orthogonality for the theta group. Source: C.-L.
Chai, Riemann's theta formula (2014), Theorem 1.2; A. Nagano, On Riemann type relations for theta
functions on bounded symmetric domains of type I, arXiv 2301.09243 (2023), Theorem 1.1; D. Mumford,
On the equations defining abelian varieties I, Invent. Math. 1 (1966) §3; G. Kempf, Linear systems
on abelian varieties, Amer. J. Math. 111 (1989) 65–94.

This file: Riemann's theta relation; largest theta constants; reduction cut out by level points.
```

**Imports**  [`Lib.Shimura.ThetaModuli.FlatClosure`](Lib.Shimura.md#libshimurathetamoduliflatclosure), [`Lib.Shimura.ThetaModuli.ThetaTorus`](Lib.Shimura.md#libshimurathetamodulithetatorus)

**Used by**  [`Lib.Shimura.Uniformisation.ModelAlongArc`](Lib.Shimura.md#libshimurauniformisationmodelalongarc)

## Lib.Shimura.Extension.ArcExtension

[Source](../../GRH/src/Lib/Shimura/Extension/ArcExtension.lean) · 79 lines in the indexed edition

```text
Known result: Homomorphisms and line bundles of abelian schemes extend from the generic fibre.
The form here holds over any valuation ring of the complex numbers (not noetherian, any rank), but
only for maps of complex tori that multiply a theta polarisation, whose kernel is killed by a unit
of the ring, by an integer. The map and the identity of bundle classes extend together, and points
extend by properness. Source: S. Bosch, W. Lütkebohmert, M. Raynaud, Néron Models (1990), 1.2/8 and
4.4/1; G. Faltings, C.-L. Chai, Degeneration of Abelian Varieties (1990), I.2.7; L. Moret-Bailly,
Pinceaux de variétés abéliennes, Astérisque 129 (1985), II.3.5.

This file: Polarisation-multiplying isogenies of complex tori extend to abelian schemes over
valuation rings.
```

**Imports**  [`Lib.Shimura.ThetaGroup.ComplexComparison`](Lib.Shimura.md#libshimurathetagroupcomplexcomparison)

**Used by**  [`Lib.Shimura.Uniformisation.ModelAlongArc`](Lib.Shimura.md#libshimurauniformisationmodelalongarc)

## Lib.Shimura.Uniformisation.ModelAlongArc

[Source](../../GRH/src/Lib/Shimura/Uniformisation/ModelAlongArc.lean) · 304 lines in the indexed edition

```text
Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Linear maps to the torsion module come from finite-adelic matrices. Objects modelled on
theta tori: uniformisation, torsion points, Weil pairing, multiplier. Isogenies of modelled PEL
abelian varieties correspond to rational matrices. Analytic families of period maps; theta
coordinates vary holomorphically after scaling. Uniformisation of the generic fibre extends over a
valuation ring by properness.
```

**Imports**  [`Lib.Shimura.Uniformisation.AppellHumbert`](Lib.Shimura.md#libshimurauniformisationappellhumbert), [`Lib.Shimura.ThetaNormality.RiemannRelation`](Lib.Shimura.md#libshimurathetanormalityriemannrelation), [`Lib.Shimura.Extension.ArcExtension`](Lib.Shimura.md#libshimuraextensionarcextension)

**Used by**  [`Lib.Shimura.Uniformisation.LiftedIsogenies`](Lib.Shimura.md#libshimurauniformisationliftedisogenies), [`Lib.Shimura.Uniformisation.BallModel`](Lib.Shimura.md#libshimurauniformisationballmodel), [`Lib.Shimura.ThetaModuli.FamilyFromPoints`](Lib.Shimura.md#libshimurathetamodulifamilyfrompoints)

## Lib.Shimura.Uniformisation.LiftedIsogenies

[Source](../../GRH/src/Lib/Shimura/Uniformisation/LiftedIsogenies.lean) · 209 lines in the indexed edition

```text
Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

Part of: Deformations of the PEL object have at most n-1 parameters (known result; see
Lib.Shimura.Deformation.TangentBound).

This file: Every full complex PEL abelian variety is uniformised by a frame and reflection.
Polarisation kernel has no p-part; maps respecting level and pairing are identity. Lifts of
multiplications are isogenies that keep the pairing; division of lifts.
```

**Imports**  [`Lib.Shimura.Deformation.DrinfeldLifting`](Lib.Shimura.md#libshimuradeformationdrinfeldlifting), [`Lib.Shimura.Uniformisation.ModelAlongArc`](Lib.Shimura.md#libshimurauniformisationmodelalongarc)

**Used by**  [`Lib.Shimura.ThetaGroup.RigidFibres`](Lib.Shimura.md#libshimurathetagrouprigidfibres), [`Lib.Shimura.Deformation.TangentBound`](Lib.Shimura.md#libshimuradeformationtangentbound)

## Lib.Shimura.ThetaGroup.RigidFibres

[Source](../../GRH/src/Lib/Shimura/ThetaGroup/RigidFibres.lean) · 69 lines in the indexed edition

```text
Known result: the theta group of an ample line bundle, with the span of sections, K(L) and
symmetric theta structures. Here it is stated for a given system of coordinates with a Heisenberg
law of odd order over a local ring. Spanning of the sections is proved by reduction from the complex
numbers, not by Riemann–Roch, and only the consequences for K(L) and uniqueness are drawn. Source:
D. Mumford, On the equations defining abelian varieties I, Invent. Math. 1 (1966), §§1–2; S. W.
Shin, Abelian varieties and Weil representations, Algebra Number Theory 6 (2012), Prop. 2.12 (over a
base); M. Bolognesi, A. Massarenti, Comment. Math. Helv. 91 (2016), Lemma 4.1 (odd type).

This file: Theta coordinates span the sections on fibres of a modelled abelian scheme.
```

**Imports**  [`Lib.Shimura.Uniformisation.LiftedIsogenies`](Lib.Shimura.md#libshimurauniformisationliftedisogenies)

**Used by**  [`Lib.Shimura.IntegralModel.UniversalPoints`](Lib.Shimura.md#libshimuraintegralmodeluniversalpoints)

## Lib.Shimura.Uniformisation.BallModel

[Source](../../GRH/src/Lib/Shimura/Uniformisation/BallModel.lean) · 196 lines in the indexed edition

```text
Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Ball model for signature (1,n-1): periods, polarisation, linearised action at fixed
points.
```

**Imports**  [`Lib.Shimura.Transfer.MarkedPairs`](Lib.Shimura.md#libshimuratransfermarkedpairs), [`Lib.Shimura.Uniformisation.ModelAlongArc`](Lib.Shimura.md#libshimurauniformisationmodelalongarc)

**Used by**  [`Lib.Shimura.IntegralModel.UniversalPoints`](Lib.Shimura.md#libshimuraintegralmodeluniversalpoints)

## Lib.Shimura.IntegralModel.UniversalPoints

[Source](../../GRH/src/Lib/Shimura/IntegralModel/UniversalPoints.lean) · 274 lines in the indexed edition

```text
Part of: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation
(known result; see Lib.Shimura.IntegralModel.ModelExistence).

Part of: Eichler–Shimura congruence relation for GU(1,n−1) at a split place: the pointwise step
(known result; see Lib.Shimura.CongruenceRelation.CongruenceStep).

This file: Deep principal levels for finitely many isogenies; finite torsion index sets. Hecke
isogenies at a split place: multiplier, action on level points, kernel in w-torsion. Kuga–Sato fibre
powers, their complex points up to isomorphism, and level covers as closures.
```

**Imports**  [`Lib.General.Geometry.Lefschetz`](Lib.General.md#libgeneralgeometrylefschetz), [`Lib.Shimura.ThetaGroup.RigidFibres`](Lib.Shimura.md#libshimurathetagrouprigidfibres), [`Lib.Shimura.Uniformisation.BallModel`](Lib.Shimura.md#libshimurauniformisationballmodel)

**Used by**  [`Lib.Shimura.CongruenceRelation.CongruenceStep`](Lib.Shimura.md#libshimuracongruencerelationcongruencestep), [`Lib.Shimura.ThetaModuli.UniversalFamily`](Lib.Shimura.md#libshimurathetamoduliuniversalfamily)

## Lib.Shimura.CongruenceRelation.CongruenceStep

[Source](../../GRH/src/Lib/Shimura/CongruenceRelation/CongruenceStep.lean) · 114 lines in the indexed edition

```text
Known result: the pointwise step of the Eichler–Shimura congruence relation for GU(1,n−1) at a
split place. Only the geometric step is treated, namely that at each geometric point of the special
fibre the Frobenius-twisted Hecke neighbour of a subspace depends only on its sum with one fixed
non-zero subspace. No ordinary locus is used, and the Möbius sum is taken with the model. Source:
Wedhorn, Congruence relations on some Shimura varieties, J. reine angew. Math. 524 (2000) 43–71; for
the method, Katz–Mazur 1985 ch. 13, Harris–Taylor 2001 III.4; for Weisner's theorem, Stanley, EC1
Cor. 3.9.3.

This file: Frobenius-twisted reduced Hecke neighbours of A depend only on A + W, some W ≠ 0.
```

**Imports**  [`Lib.Shimura.IntegralModel.UniversalPoints`](Lib.Shimura.md#libshimuraintegralmodeluniversalpoints)

**Used by**  [`Lib.Shimura.IntegralModel.ModelExistence`](Lib.Shimura.md#libshimuraintegralmodelmodelexistence)

## Lib.Shimura.GoodReduction.HermitianAction

[Source](../../GRH/src/Lib/Shimura/GoodReduction/HermitianAction.lean) · 107 lines in the indexed edition

```text
Part of: Good reduction of unitary PEL abelian varieties, in analytic form (no toric
degeneration) (known result; see Lib.Shimura.GoodReduction.ArcReduction).

This file: Polarised torus with multiplications: canonical multiplier, normalised translations,
isogeny kernels and degree.
```

**Imports**  [`Lib.Shimura.GoodReduction.ThetaOrthogonality`](Lib.Shimura.md#libshimuragoodreductionthetaorthogonality), [`Lib.Shimura.AbelianScheme.ThetaFamily`](Lib.Shimura.md#libshimuraabelianschemethetafamily)

**Used by**  [`Lib.Shimura.GoodReduction.GaussUnfolding`](Lib.Shimura.md#libshimuragoodreductiongaussunfolding)

## Lib.Shimura.GoodReduction.GaussUnfolding

[Source](../../GRH/src/Lib/Shimura/GoodReduction/GaussUnfolding.lean) · 86 lines in the indexed edition

```text
General lemmas of algebraic number theory (textbook or folklore).

Part of: Good reduction of unitary PEL abelian varieties, in analytic form (no toric degeneration)
(known result; see Lib.Shimura.GoodReduction.ArcReduction).

This file: Mean of the theta kernel as Gauss sum times Gaussian integral; real fourth power.
```

**Imports**  [`Lib.Shimura.GoodReduction.HermitianAction`](Lib.Shimura.md#libshimuragoodreductionhermitianaction)

**Used by**  [`Lib.Shimura.GoodReduction.PeakContraction`](Lib.Shimura.md#libshimuragoodreductionpeakcontraction)

## Lib.Shimura.GoodReduction.PeakContraction

[Source](../../GRH/src/Lib/Shimura/GoodReduction/PeakContraction.lean) · 240 lines in the indexed edition

```text
Part of: Good reduction of unitary PEL abelian varieties, in analytic form (no toric
degeneration) (known result; see Lib.Shimura.GoodReduction.ArcReduction).

This file: Theta identity by Schur, kernel of c keeps peaks, descent and contraction of defects.
```

**Imports**  [`Lib.Shimura.GoodReduction.GaussUnfolding`](Lib.Shimura.md#libshimuragoodreductiongaussunfolding)

**Used by**  [`Lib.Shimura.GoodReduction.ArcReduction`](Lib.Shimura.md#libshimuragoodreductionarcreduction)

## Lib.Shimura.ThetaModuli.FamilyFromPoints

[Source](../../GRH/src/Lib/Shimura/ThetaModuli/FamilyFromPoints.lean) · 198 lines in the indexed edition

```text
Part of: Moduli of abelian varieties by theta values (theta-null embedding, universal family)
(known result; see Lib.Shimura.ThetaModuli.UniversalFamily).

This file: Closure of theta points is an abelian scheme with action and theta structure.
```

**Imports**  [`Lib.Shimura.Uniformisation.ModelAlongArc`](Lib.Shimura.md#libshimurauniformisationmodelalongarc)

**Used by**  [`Lib.Shimura.GoodReduction.ArcReduction`](Lib.Shimura.md#libshimuragoodreductionarcreduction)

## Lib.Shimura.GoodReduction.ArcReduction

[Source](../../GRH/src/Lib/Shimura/GoodReduction/ArcReduction.lean) · 44 lines in the indexed edition

```text
Known result: Good reduction of unitary PEL abelian varieties, in analytic form (no toric
degeneration). Here a torus with polarisation prime to p is assumed to have arbitrarily expanding
non-unit multipliers dividing a power of p, prime to their conjugates, whose conjugates have unit
determinant on the Lie algebra. Then the sup of a valuation of theta values at torsion points is
multiplicative. Source: K.-W. Lan, Elevators for degenerations of PEL structures, Math. Res. Lett.
18 (2011); R. Kottwitz, Points on some Shimura varieties over finite fields, J. Amer. Math. Soc. 5
(1992), §5 (division algebra case); for the CM case B. Conrad, Semistable reduction for abelian
varieties (notes), Prop. 6.3, after Serre and Tate, Ann. of Math. 88 (1968).

This file: Theta tori over good places have multiplicative sup norm; degree and level are units.
```

**Imports**  [`Lib.Shimura.GoodReduction.PeakContraction`](Lib.Shimura.md#libshimuragoodreductionpeakcontraction), [`Lib.Shimura.ThetaModuli.FamilyFromPoints`](Lib.Shimura.md#libshimurathetamodulifamilyfrompoints)

**Used by**  [`Lib.Shimura.ThetaModuli.UniversalFamily`](Lib.Shimura.md#libshimurathetamoduliuniversalfamily)

## Lib.Shimura.Deformation.TangentBound

[Source](../../GRH/src/Lib/Shimura/Deformation/TangentBound.lean) · 123 lines in the indexed edition

```text
Known result: Deformations of the PEL object have at most n-1 parameters. Only the upper bound
for first-order deformations is proved here, at every good place. The proof works on the finite
group scheme of w-torsion with Drinfeld's lifting lemma, without p-divisible groups or crystals.
Source: N. Katz, Serre–Tate local moduli, LNM 868 (1981), §1 (Drinfeld's lemma); J. Lubin, J. Tate,
Formal moduli for one-parameter formal Lie groups, Bull. SMF 94 (1966); M. Harris, R. Taylor, The
Geometry and Cohomology of Some Simple Shimura Varieties (2001), III.4.1.
```

**Imports**  [`Lib.Shimura.Uniformisation.LiftedIsogenies`](Lib.Shimura.md#libshimurauniformisationliftedisogenies)

**Used by**  [`Lib.Shimura.ThetaModuli.UniversalFamily`](Lib.Shimura.md#libshimurathetamoduliuniversalfamily)

## Lib.Shimura.ThetaModuli.UniversalFamily

[Source](../../GRH/src/Lib/Shimura/ThetaModuli/UniversalFamily.lean) · 226 lines in the indexed edition

```text
Known result: Moduli of abelian varieties by theta values (theta-null embedding, universal
family). Here the base is the closure of theta values at level points of PEL tori rather than being
cut out by quartic relations, the theta group is odd, and residue characteristic 2 is allowed.
Flatness comes from constant Hilbert ranks, and the group law and action come from an r-fold Riemann
theta relation. Source: D. Mumford, On the equations defining abelian varieties II, Invent. Math. 3
(1967) 75-135, section 6; theta groups in part I, Invent. Math. 1 (1966).

Part of: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation (known
result; see Lib.Shimura.IntegralModel.ModelExistence).

This file: Analytic families immerse, finitely many meet every point; covers have only the expected
points. Universal theta family over a smooth projective base, uniformised by balls.
```

**Imports**  [`Lib.Shimura.IntegralModel.UniversalPoints`](Lib.Shimura.md#libshimuraintegralmodeluniversalpoints), [`Lib.Shimura.GoodReduction.ArcReduction`](Lib.Shimura.md#libshimuragoodreductionarcreduction), [`Lib.Shimura.Deformation.TangentBound`](Lib.Shimura.md#libshimuradeformationtangentbound)

**Used by**  [`Lib.Shimura.IntegralModel.ModelExistence`](Lib.Shimura.md#libshimuraintegralmodelmodelexistence)

## Lib.Shimura.IntegralModel.ModelExistence

[Source](../../GRH/src/Lib/Shimura/IntegralModel/ModelExistence.lean) · 94 lines in the indexed edition

```text
Known result: integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation.
Here the smooth proper base is a closure of theta values with no moduli property, and the congruence
relation at good split places is part of the statement. The covers are reduced projective closures
of tuples of isogenous points, are Galois on points in characteristic zero, and are not claimed
smooth. Source: Harris, Taylor, The geometry and cohomology of some simple Shimura varieties, 2001,
III.4; Kottwitz, Points on some Shimura varieties over finite fields, JAMS 5 (1992), §5.

This file: Integral Kuga-Sato model with Hecke covers and congruence relation exists.
```

**Imports**  [`Lib.Shimura.CongruenceRelation.CongruenceStep`](Lib.Shimura.md#libshimuracongruencerelationcongruencestep), [`Lib.Shimura.ThetaModuli.UniversalFamily`](Lib.Shimura.md#libshimurathetamoduliuniversalfamily)

**Used by**  [`Lib.GaloisRep.Main.SeedRepresentation`](Lib.GaloisRep.md#libgaloisrepmainseedrepresentation)

## Lib.Shimura.ComplexTheta.PeriodVanishing

[Source](../../GRH/src/Lib/Shimura/ComplexTheta/PeriodVanishing.lean) · 98 lines in the indexed edition

```text
Known result: Fourier coefficients of theta lifts as periods over stabilisers. Here one
non-degenerate coefficient of a theta lift to a split unitary group is unfolded once by Witt's
theorem. Hence a form on the definite U(n) orthogonal to the theta kernels of the split space has
zero period over the complementary unitary group. Source: P. Walls, The theta correspondence,
periods of automorphic forms and special values of standard automorphic L-functions, arXiv
1501.01565 (2015), Prop. 2.1.1; S. Rallis, On the Howe duality conjecture, Compositio Math. 51
(1984) 333–399.

This file: Vanishing theta descent to the split group forces zero period over the stabiliser.
```

**Imports**  [`Lib.SiegelWeil.SingularForms.SingularForms`](Lib.SiegelWeil.md#libsiegelweilsingularformssingularforms), [`Lib.Weil.DualPair.FourierCoefficient`](Lib.Weil.md#libweildualpairfouriercoefficient)

**Used by**  [`New.Rows.MemberOrthogonality`](New.Rows.md#newrowsmemberorthogonality)
