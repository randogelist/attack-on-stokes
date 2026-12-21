# Lib.General

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## Lib.General.LinearAlgebra.Base

[Source](../../GRH/src/Lib/General/LinearAlgebra/Base.lean) · 157 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

This file: Instance priorities, shortcut instances, simp set-up; Mathlib matrix lemmas restated with
classical decidability.
```

**Imports**  [Mathlib](../../NativeMathlib/MMSMFoundation/Mathlib.lean)

**Used by**  [`Lib.General.Analysis.ZpowSum`](Lib.General.md#libgeneralanalysiszpowsum), [`Lib.Adelic.Adeles.CoprimeValuation`](Lib.Adelic.md#libadelicadelescoprimevaluation), [`Lib.General.Analysis.OstrowskiTaussky`](Lib.General.md#libgeneralanalysisostrowskitaussky), [`Lib.General.Groups.ValuationPair`](Lib.General.md#libgeneralgroupsvaluationpair), [`Lib.General.LinearAlgebra.PartialDerivComm`](Lib.General.md#libgenerallinearalgebrapartialderivcomm), [`Lib.ClassField.GaloisCohomology.ContinuousCocycles`](Lib.ClassField.md#libclassfieldgaloiscohomologycontinuouscocycles), [`Lib.ClassField.Places.GaloisDefs`](Lib.ClassField.md#libclassfieldplacesgaloisdefs), [`Lib.General.Algebra.AdicRingHomExt`](Lib.General.md#libgeneralalgebraadicringhomext), [`Lib.General.LinearAlgebra.SubmersionZero`](Lib.General.md#libgenerallinearalgebrasubmersionzero), [`Lib.Cohomology.Etale.Defs`](Lib.Cohomology.md#libcohomologyetaledefs), [`Lib.General.Geometry.ReducedClosure`](Lib.General.md#libgeneralgeometryreducedclosure)

## Lib.General.Analysis.ZpowSum

[Source](../../GRH/src/Lib/General/Analysis/ZpowSum.lean) · 87 lines in the indexed edition

```text
General lemmas (textbook or folklore) of algebraic number theory, commutative algebra and
analysis.

This file: General facts on differents, root discriminants; ramified ideals divide the different.
One-dimensional Sobolev trace inequality, iterated at a cube corner for families.
```

**Imports**  [`Lib.General.LinearAlgebra.Base`](Lib.General.md#libgenerallinearalgebrabase)

**Used by**  [`Lib.General.NumberTheory.QuadField`](Lib.General.md#libgeneralnumbertheoryquadfield), [`Lib.General.LinearAlgebra.AdelicRingDefs`](Lib.General.md#libgenerallinearalgebraadelicringdefs), [`Lib.DiscreteSeries.CuspKernel.CircleMean`](Lib.DiscreteSeries.md#libdiscreteseriescuspkernelcirclemean), [`Lib.General.Algebra.TangentNakayama`](Lib.General.md#libgeneralalgebratangentnakayama)

## Lib.General.NumberTheory.Embeddings

[Source](../../GRH/src/Lib/General/NumberTheory/Embeddings.lean) · 18 lines in the indexed edition

```text
General lemmas of algebraic number theory (textbook or folklore).

This file: Complex embeddings of a totally complex field come in conjugate pairs.
```

**Imports**  [`Lib.Adelic.Adeles.CoprimeValuation`](Lib.Adelic.md#libadelicadelescoprimevaluation)

**Used by**  [`Lib.General.NumberTheory.QuadField`](Lib.General.md#libgeneralnumbertheoryquadfield), [`Lib.Adelic.Adeles.AdditiveCharBasic`](Lib.Adelic.md#libadelicadelesadditivecharbasic)

## Lib.General.NumberTheory.QuadField

[Source](../../GRH/src/Lib/General/NumberTheory/QuadField.lean) · 136 lines in the indexed edition

```text
General lemmas of algebraic number theory (textbook or folklore).

This file: Imaginary quadratic field Q(√-d): degree, CM structure, integers, different, quadratic
character.
```

**Imports**  [`Lib.General.Analysis.ZpowSum`](Lib.General.md#libgeneralanalysiszpowsum), [`Lib.General.NumberTheory.Embeddings`](Lib.General.md#libgeneralnumbertheoryembeddings)

**Used by**  [`Lib.General.NumberTheory.QuadFieldSplitting`](Lib.General.md#libgeneralnumbertheoryquadfieldsplitting), [`Lib.General.NumberTheory.Valuation`](Lib.General.md#libgeneralnumbertheoryvaluation)

## Lib.General.NumberTheory.QuadFieldSplitting

[Source](../../GRH/src/Lib/General/NumberTheory/QuadFieldSplitting.lean) · 111 lines in the indexed edition

```text
General lemmas of algebraic number theory (textbook or folklore).

This file: Primes and residue degrees, Frobenius on quadratic integers, lifting the exponent at 2.
Decomposition of rational primes in Q(√-d) by the Legendre symbol.
```

**Imports**  [`Lib.General.NumberTheory.QuadField`](Lib.General.md#libgeneralnumbertheoryquadfield)

**Used by**  [`Lib.Analytic.Landau.PolarLandau`](Lib.Analytic.md#libanalyticlandaupolarlandau), [`Lib.CM.Sigma.CurveTheta`](Lib.CM.md#libcmsigmacurvetheta), [`Lib.Shimura.IntegralModel.NeatLevel`](Lib.Shimura.md#libshimuraintegralmodelneatlevel)

## Lib.General.Analysis.OstrowskiTaussky

[Source](../../GRH/src/Lib/General/Analysis/OstrowskiTaussky.lean) · 101 lines in the indexed edition

```text
General lemmas of real and complex analysis (textbook or folklore).

This file: Elementary lower bound n ≤ φ(n)(2 log n + 1) for Euler's totient. Schur polynomials in
polynomial coefficients; bialternant formula with the Vandermonde determinant. Tube lemma for a
jointly continuous map over a compact set. Strong integral of a family of bounded operators; small
calculus helpers. Ostrowski-Taussky determinant inequality; operator norm versus matrix entries.
```

**Imports**  [`Lib.General.LinearAlgebra.Base`](Lib.General.md#libgenerallinearalgebrabase)

**Used by**  [`Lib.General.NumberTheory.ProcyclicImage`](Lib.General.md#libgeneralnumbertheoryprocyclicimage), [`Lib.Adelic.Adeles.AdeleTopology`](Lib.Adelic.md#libadelicadelesadeletopology), [`Lib.General.Combinatorics.Average`](Lib.General.md#libgeneralcombinatoricsaverage), [`Lib.General.Analysis.HolomorphicIntegral`](Lib.General.md#libgeneralanalysisholomorphicintegral), [`Lib.General.LinearAlgebra.HaarUnique`](Lib.General.md#libgenerallinearalgebrahaarunique), [`Lib.ClassField.Places.LocalDefs`](Lib.ClassField.md#libclassfieldplaceslocaldefs)

## Lib.General.NumberTheory.ProcyclicImage

[Source](../../GRH/src/Lib/General/NumberTheory/ProcyclicImage.lean) · 27 lines in the indexed edition

```text
General lemmas of algebraic number theory (textbook or folklore).

This file: Compact subgroups of l-adic units (1 mod 4) are procyclic.
```

**Imports**  [`Lib.General.Analysis.OstrowskiTaussky`](Lib.General.md#libgeneralanalysisostrowskitaussky)

**Used by**  [`Lib.General.NumberTheory.ClassNumberBound`](Lib.General.md#libgeneralnumbertheoryclassnumberbound)

## Lib.General.NumberTheory.ClassNumberBound

[Source](../../GRH/src/Lib/General/NumberTheory/ClassNumberBound.lean) · 22 lines in the indexed edition

```text
General lemmas of algebraic number theory (textbook or folklore).

This file: Crude bound for the class number by degree and discriminant.
```

**Imports**  [`Lib.General.NumberTheory.ProcyclicImage`](Lib.General.md#libgeneralnumbertheoryprocyclicimage)

**Used by**  [`Lib.General.Algebra.SumOverUnits`](Lib.General.md#libgeneralalgebrasumoverunits)

## Lib.General.Algebra.SumOverUnits

[Source](../../GRH/src/Lib/General/Algebra/SumOverUnits.lean) · 7 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

This file: Sum over Z/N, N prime, splits as zero term plus sum over units.
```

**Imports**  [`Lib.General.NumberTheory.ClassNumberBound`](Lib.General.md#libgeneralnumbertheoryclassnumberbound)

**Used by**  [`Lib.General.NumberTheory.ZeroSymmetry`](Lib.General.md#libgeneralnumbertheoryzerosymmetry)

## Lib.General.NumberTheory.ZeroSymmetry

[Source](../../GRH/src/Lib/General/NumberTheory/ZeroSymmetry.lean) · 30 lines in the indexed edition

```text
General lemmas of algebraic number theory (textbook or folklore).

This file: Symmetry of zeros of Dirichlet L-functions from the functional equation, imprimitive
characters included.
```

**Imports**  [`Lib.General.Algebra.SumOverUnits`](Lib.General.md#libgeneralalgebrasumoverunits)

**Used by**  [`Lib.Analytic.PolyaVinogradov.PolyaVinogradov`](Lib.Analytic.md#libanalyticpolyavinogradovpolyavinogradov), [`Lib.Cyclotomic.Voronoi.StickelbergerInteger`](Lib.Cyclotomic.md#libcyclotomicvoronoistickelbergerinteger)

## Lib.General.Groups.ValuationPair

[Source](../../GRH/src/Lib/General/Groups/ValuationPair.lean) · 393 lines in the indexed edition

```text
General lemmas of group theory (textbook or folklore).

This file: Unitary group of a form over a star ring; integral, congruence subgroups; topology
instances. Abstract Heisenberg bicharacter, representation, vacuum function and group action with
cocycle. Twisted norm and its basic laws, tame cyclic actions, profinite rings. Ring pairs behaving
as valuation rings after patching along idempotents.
```

**Imports**  [`Lib.General.LinearAlgebra.Base`](Lib.General.md#libgenerallinearalgebrabase)

**Used by**  [`Lib.General.LinearAlgebra.ValuedMatrix`](Lib.General.md#libgenerallinearalgebravaluedmatrix), [`Lib.General.LinearAlgebra.ExtendColumns`](Lib.General.md#libgenerallinearalgebraextendcolumns), [`Lib.Adelic.Adeles.AdditiveCharDefs`](Lib.Adelic.md#libadelicadelesadditivechardefs), [`Lib.Weil.Construction.SubmoduleNormedSpace`](Lib.Weil.md#libweilconstructionsubmodulenormedspace), [`Lib.General.LinearAlgebra.HuaIntegral`](Lib.General.md#libgenerallinearalgebrahuaintegral)

## Lib.General.LinearAlgebra.ValuedMatrix

[Source](../../GRH/src/Lib/General/LinearAlgebra/ValuedMatrix.lean) · 83 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

This file: Polynomials in matrices: adjoints, base change, invertibility, characteristic polynomial
divisibility. Diagonalisation with simple roots; Sylvester's law of inertia. Valuation bounds for
matrix products; GL_n(O) as integral entries with unit determinant.
```

**Imports**  [`Lib.General.Groups.ValuationPair`](Lib.General.md#libgeneralgroupsvaluationpair)

**Used by**  [`Lib.GaloisRep.Hilbert90.TameDescent`](Lib.GaloisRep.md#libgaloisrephilbert90tamedescent), [`Lib.Adelic.Unitary.SpaceDefs`](Lib.Adelic.md#libadelicunitaryspacedefs), [`Lib.LocalGL.Green.CuspidalSupport`](Lib.LocalGL.md#liblocalglgreencuspidalsupport), [`Lib.Shimura.Uniformisation.Frames`](Lib.Shimura.md#libshimurauniformisationframes)

## Lib.General.LinearAlgebra.ExtendColumns

[Source](../../GRH/src/Lib/General/LinearAlgebra/ExtendColumns.lean) · 185 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

Part of: Poincaré series along a Bessel subgroup, unfolding; unipotent strong approximation (known
result; see Lib.Adelic.Poincare.BesselSubgroup).

This file: Kronecker products, parabolic, unitriangular, Levi, parahoric subgroups; Bessel subgroups
and frame of the space. Independent columns extend to an invertible matrix; standard inclusion is
injective.
```

**Imports**  [`Lib.General.Groups.ValuationPair`](Lib.General.md#libgeneralgroupsvaluationpair)

**Used by**  [`Lib.General.LinearAlgebra.AdelicRingDefs`](Lib.General.md#libgenerallinearalgebraadelicringdefs), [`Lib.Weil.DualPair.Kronecker`](Lib.Weil.md#libweildualpairkronecker)

## Lib.General.LinearAlgebra.AdelicRingDefs

[Source](../../GRH/src/Lib/General/LinearAlgebra/AdelicRingDefs.lean) · 104 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

General lemmas of commutative and general algebra (textbook or folklore).

Set-up used by: Gauss sums of a character of the determinant over matrix rings.

This file: Generalised inverses, factorisation through a column space, ye + bx = 1 over a field.
Linear duality: vectors agreeing under all annihilating functionals agree modulo two subspaces.
Integral vectors and matrices over a subring, generalised index, lattices, congruence levels.
```

**Imports**  [`Lib.General.LinearAlgebra.ExtendColumns`](Lib.General.md#libgenerallinearalgebraextendcolumns), [`Lib.General.Analysis.ZpowSum`](Lib.General.md#libgeneralanalysiszpowsum)

**Used by**  [`Lib.General.LinearAlgebra.ColumnLattices`](Lib.General.md#libgenerallinearalgebracolumnlattices), [`Lib.Weil.GaussSum.LocalHomUnit`](Lib.Weil.md#libweilgausssumlocalhomunit)

## Lib.General.LinearAlgebra.PartialDerivComm

[Source](../../GRH/src/Lib/General/LinearAlgebra/PartialDerivComm.lean) · 168 lines in the indexed edition

```text
Known result: Amitsur's formula for the characteristic polynomial of a sum (integrality
consequence). Only the integrality consequence is treated, namely that if an algebra is spanned by
elements whose characteristic polynomials have coefficients in a smaller ring, then all its elements
have this property. This also holds for square matrices over the algebra, read as block matrices.
Source: S. A. Amitsur, On the characteristic polynomial of a sum of matrices, Linear and Multilinear
Algebra 8 (1980), no. 3, 177-182; G. Chenevier, The p-adic analytic space of pseudocharacters, 2014,
(1.5).

Part of: Abstract Hecke operators of a pair (G,K), level eigenspaces, weighted class sums (known
result; see Lib.Adelic.Hecke.ClassMean).

This file: Characteristic polynomials over a subring pass from spanning elements to the whole
algebra. Abstract Hecke operators, level eigenspaces, weighted class sums, indices of compact open
subgroups. Jacobi's formula: derivative of the determinant at the identity is the trace.
```

**Imports**  [`Lib.General.LinearAlgebra.Base`](Lib.General.md#libgenerallinearalgebrabase)

**Used by**  [`Lib.Adelic.Hecke.HeckeBasic`](Lib.Adelic.md#libadelicheckeheckebasic), [`Lib.General.Measure.SubgroupIntegral`](Lib.General.md#libgeneralmeasuresubgroupintegral), [`Lib.DiscreteSeries.FlenstedJensen.RepresentationDefs`](Lib.DiscreteSeries.md#libdiscreteseriesflenstedjensenrepresentationdefs), [`New.Selmer.RibetCramer`](New.Selmer.md#newselmerribetcramer)

## Lib.General.LinearAlgebra.ColumnLattices

[Source](../../GRH/src/Lib/General/LinearAlgebra/ColumnLattices.lean) · 176 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

Known result: commutativity of the spherical Hecke algebra of GL_n and the Eichler commutation
relation. Only split places of unitary groups are treated, and commutativity is proved by Gelfand's
trick. The relation is an identity of Hecke polynomials on the unramified datum, obtained by summing
over subspaces of the residue space, without the Satake transform. Source: T. Tamagawa, On the zeta
functions of a division algebra, Ann. Math. 77 (1963); S. Rallis, Langlands' functoriality and the
Weil representation, Amer. J. Math. 104 (1982); R. Howe, Theta series and invariant theory,
Corvallis 1979.

This file: Smith normal form over rings that are valuation rings up to idempotents. Integral and
unimodular matrices, congruence subgroups of unitary groups: basic lemmas. Inverse transpose,
adjoints of spherical Hecke operators, commutativity by Gelfand's trick. Basic facts on integral
lattices, column spans and generalised index over a subring.
```

**Imports**  [`Lib.General.LinearAlgebra.AdelicRingDefs`](Lib.General.md#libgenerallinearalgebraadelicringdefs), [`Lib.Adelic.Hecke.HeckeBasic`](Lib.Adelic.md#libadelicheckeheckebasic)

**Used by**  [`Lib.Adelic.Witt.FrameAction`](Lib.Adelic.md#libadelicwittframeaction), [`Lib.General.Measure.HaarModulus`](Lib.General.md#libgeneralmeasurehaarmodulus), [`Lib.General.Algebra.ZerosCostDegree`](Lib.General.md#libgeneralalgebrazeroscostdegree), [`Lib.Adelic.Unitary.CongruenceLevel`](Lib.Adelic.md#libadelicunitarycongruencelevel)

## Lib.General.Measure.SubgroupIntegral

[Source](../../GRH/src/Lib/General/Measure/SubgroupIntegral.lean) · 69 lines in the indexed edition

```text
General lemmas of measure and integration (textbook or folklore).

Part of: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity (known
result; see Lib.Adelic.QuotientMeasure.Unimodular).

This file: Quotient measure defined by a cutoff weight of mass one on each orbit. Haar integrals
over subgroups: translation, character orthogonality, sums over finite quotients.
```

**Imports**  [`Lib.General.LinearAlgebra.PartialDerivComm`](Lib.General.md#libgenerallinearalgebrapartialderivcomm)

**Used by**  [`Lib.Adelic.Unitary.SpaceDefs`](Lib.Adelic.md#libadelicunitaryspacedefs), [`Lib.Adelic.QuotientMeasure.Packing`](Lib.Adelic.md#libadelicquotientmeasurepacking), [`Lib.Adelic.Hecke.ClassMean`](Lib.Adelic.md#libadelicheckeclassmean), [`Lib.DiscreteSeries.Bruhat.BigCell`](Lib.DiscreteSeries.md#libdiscreteseriesbruhatbigcell)

## Lib.General.Analysis.FundamentalDomain

[Source](../../GRH/src/Lib/General/Analysis/FundamentalDomain.lean) · 128 lines in the indexed edition

```text
General lemmas of real and complex analysis (textbook or folklore).

This file: Fourier inversion and uniqueness on a compact abelian quotient, via Stone-Weierstrass.
Mean over compact quotient equals fundamental-domain average; unfolding of sums over a lattice.
Bounded fundamental domain for a number field in adeles, with its volume.
```

**Imports**  [`Lib.Adelic.QuotientMeasure.PeriodicMean`](Lib.Adelic.md#libadelicquotientmeasureperiodicmean), [`Lib.Adelic.QuotientMeasure.Unimodular`](Lib.Adelic.md#libadelicquotientmeasureunimodular)

**Used by**  [`Lib.Adelic.Adeles.RationalPoints`](Lib.Adelic.md#libadelicadelesrationalpoints), [`Lib.Shimura.ComplexTheta.ThetaDimension`](Lib.Shimura.md#libshimuracomplexthetathetadimension)

## Lib.General.Measure.HaarModulus

[Source](../../GRH/src/Lib/General/Measure/HaarModulus.lean) · 106 lines in the indexed edition

```text
General lemmas of measure and integration (textbook or folklore).

General lemmas of commutative and general algebra (textbook or folklore).

This file: Haar measure push-forwards, modulus versus index, modulus of GL_n equals modulus of
determinant.
```

**Imports**  [`Lib.General.LinearAlgebra.ColumnLattices`](Lib.General.md#libgenerallinearalgebracolumnlattices)

**Used by**  [`Lib.General.Algebra.GeneralisedIndex`](Lib.General.md#libgeneralalgebrageneralisedindex), [`Lib.Weil.Fock.FockAction`](Lib.Weil.md#libweilfockfockaction), [`Lib.General.Measure.Place`](Lib.General.md#libgeneralmeasureplace)

## Lib.General.Algebra.GeneralisedIndex

[Source](../../GRH/src/Lib/General/Algebra/GeneralisedIndex.lean) · 38 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

This file: Generalised index is invariant under the involution; lattice index is index of the
determinant.
```

**Imports**  [`Lib.General.Measure.HaarModulus`](Lib.General.md#libgeneralmeasurehaarmodulus)

**Used by**  [`Lib.Adelic.Adeles.AdelicModulus`](Lib.Adelic.md#libadelicadelesadelicmodulus), [`Lib.General.Algebra.BlockFittingBound`](Lib.General.md#libgeneralalgebrablockfittingbound)

## Lib.General.Algebra.InertResidue

[Source](../../GRH/src/Lib/General/Algebra/InertResidue.lean) · 30 lines in the indexed edition

```text
A general count of the fixed points of an involution on a finite field, applied to finite places
of a stably unramified CM field: a place with w̄ = w has norm r ^ 2 with r ≡ 3 mod 4, so a place of
prime norm is split.
```

**Imports**  [`Lib.Adelic.Adeles.AdeleIdempotent`](Lib.Adelic.md#libadelicadelesadeleidempotent), [`Lib.Weil.Construction.GaussSumSign`](Lib.Weil.md#libweilconstructiongausssumsign)

**Used by**  [`Lib.Adelic.Adeles.AdelicModulus`](Lib.Adelic.md#libadelicadelesadelicmodulus)

## Lib.General.Combinatorics.Average

[Source](../../GRH/src/Lib/General/Combinatorics/Average.lean) · 115 lines in the indexed edition

```text
General lemmas of combinatorics (textbook or folklore).

This file: Localisation identity for Schur polynomials; extracting Schur weights by algebraic
independence of embeddings. Means, inner product, characters, irreducible characters, group-algebra
elements of a finite group. Elementary rules for means of complex functions over finite sets and
groups.
```

**Imports**  [`Lib.General.Analysis.OstrowskiTaussky`](Lib.General.md#libgeneralanalysisostrowskitaussky)

**Used by**  [`Lib.General.Groups.VirtualCharacters`](Lib.General.md#libgeneralgroupsvirtualcharacters)

## Lib.General.Groups.VirtualCharacters

[Source](../../GRH/src/Lib/General/Groups/VirtualCharacters.lean) · 76 lines in the indexed edition

```text
General lemmas of group theory (textbook or folklore).

This file: Basic properties of characters and virtual characters of finite groups.
```

**Imports**  [`Lib.General.Combinatorics.Average`](Lib.General.md#libgeneralcombinatoricsaverage)

**Used by**  [`Lib.General.Groups.CentralProjections`](Lib.General.md#libgeneralgroupscentralprojections)

## Lib.General.Groups.CentralProjections

[Source](../../GRH/src/Lib/General/Groups/CentralProjections.lean) · 49 lines in the indexed edition

```text
General lemmas of group theory (textbook or folklore).

This file: Central idempotents of group algebras and their tensor products over product groups.
```

**Imports**  [`Lib.General.Groups.VirtualCharacters`](Lib.General.md#libgeneralgroupsvirtualcharacters)

**Used by**  [`Lib.General.Groups.IrreducibleCharacters`](Lib.General.md#libgeneralgroupsirreduciblecharacters)

## Lib.General.Groups.IrreducibleCharacters

[Source](../../GRH/src/Lib/General/Groups/IrreducibleCharacters.lean) · 62 lines in the indexed edition

```text
General lemmas of group theory (textbook or folklore).

This file: Recognising irreducible and virtual characters by pairings; when a character's projector
vanishes.
```

**Imports**  [`Lib.General.Groups.CentralProjections`](Lib.General.md#libgeneralgroupscentralprojections)

**Used by**  [`Lib.LocalGL.Green.MackeyFormula`](Lib.LocalGL.md#liblocalglgreenmackeyformula)

## Lib.General.Algebra.FaithfulChar

[Source](../../GRH/src/Lib/General/Algebra/FaithfulChar.lean) · 17 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

This file: A faithful complex character of the units of the algebraic closure of F_q exists.
```

**Imports**  [`Lib.LocalGL.Green.GreenTau`](Lib.LocalGL.md#liblocalglgreengreentau)

**Used by**  [`Lib.LocalGL.Green.LabelDegree`](Lib.LocalGL.md#liblocalglgreenlabeldegree)

## Lib.General.Groups.CentralConvolution

[Source](../../GRH/src/Lib/General/Groups/CentralConvolution.lean) · 25 lines in the indexed edition

```text
General lemmas of group theory (textbook or folklore).

This file: Central projections of a group algebra act as orthogonal projections; convolution
contracts.
```

**Imports**  [`Lib.LocalGL.Green.LabelIdempotents`](Lib.LocalGL.md#liblocalglgreenlabelidempotents)

**Used by**  [`New.Trace.BadShare`](New.Trace.md#newtracebadshare)

## Lib.General.Algebra.ZerosCostDegree

[Source](../../GRH/src/Lib/General/Algebra/ZerosCostDegree.lean) · 302 lines in the indexed edition

```text
Known result: Combinatorial Nullstellensatz with multiplicity. Over any field, the grid is
replaced by a set of at least ∏κ(u) points at which each u^κ(u) agrees with a polynomial of lower
weighted degree, where u has weight 1/κ(u). A nonzero polynomial vanishing to order d at all the
points then has a monomial of weighted degree at least d. Source: Alon, Combinatorial
Nullstellensatz (1999); Ball–Serra, Punctured combinatorial Nullstellensätze (2009).

Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character (known
result; see Lib.GLn.SchurModule.MinorBasis).

This file: Schur modules, Weyl lattices, Fischer product, kernel, Gram form, symmetric powers:
definitions. High-order vanishing at all points of a complete intersection forces large weighted
degree.
```

**Imports**  [`Lib.General.LinearAlgebra.ColumnLattices`](Lib.General.md#libgenerallinearalgebracolumnlattices)

**Used by**  [`Lib.General.Algebra.JetChainRule`](Lib.General.md#libgeneralalgebrajetchainrule), [`Lib.GLn.SchurModule.Nabla`](Lib.GLn.md#libglnschurmodulenabla), [`New.TwistedHecke.TwistingData`](New.TwistedHecke.md#newtwistedhecketwistingdata), [`New.DiscreteSeries.BesselExistence`](New.DiscreteSeries.md#newdiscreteseriesbesselexistence)

## Lib.General.Analysis.HolomorphicIntegral

[Source](../../GRH/src/Lib/General/Analysis/HolomorphicIntegral.lean) · 120 lines in the indexed edition

```text
General lemmas of real and complex analysis (textbook or folklore).

This file: Holomorphic implies analytic in several variables; analyticity of parameter integrals.
Cauchy estimate, holomorphy of parametric integrals, Mellin integrals on a strip.
```

**Imports**  [`Lib.General.Analysis.OstrowskiTaussky`](Lib.General.md#libgeneralanalysisostrowskitaussky)

**Used by**  [`Lib.Shimura.Uniformisation.LieExponential`](Lib.Shimura.md#libshimurauniformisationlieexponential), [`Lib.ClassField.HeckeL.HeckeContinuation`](Lib.ClassField.md#libclassfieldheckelheckecontinuation), [`Lib.Weil.Fock.FockTensor`](Lib.Weil.md#libweilfockfocktensor), [`Lib.General.LinearAlgebra.ExpSurjective`](Lib.General.md#libgenerallinearalgebraexpsurjective), [`New.RealPlace.GramSectionBounds`](New.RealPlace.md#newrealplacegramsectionbounds)

## Lib.General.LinearAlgebra.HaarUnique

[Source](../../GRH/src/Lib/General/LinearAlgebra/HaarUnique.lean) · 109 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

General lemmas of real and complex analysis (textbook or folklore).

This file: Complex Gaussian integral for matrices of positive real part; linear change of variables.
Determinant is monotone in the semidefinite order; matrix Bessel inequality for contractions.
Reindexing, currying and flipping product measures preserve measure. Haar measures giving one
function integral one are equal.
```

**Imports**  [`Lib.General.Analysis.OstrowskiTaussky`](Lib.General.md#libgeneralanalysisostrowskitaussky)

**Used by**  [`Lib.General.LinearAlgebra.HuaIntegral`](Lib.General.md#libgenerallinearalgebrahuaintegral), [`Lib.Weil.Construction.Model`](Lib.Weil.md#libweilconstructionmodel), [`New.TwistedHecke.InterlacingCone`](New.TwistedHecke.md#newtwistedheckeinterlacingcone)

## Lib.General.LinearAlgebra.HuaIntegral

[Source](../../GRH/src/Lib/General/LinearAlgebra/HuaIntegral.lean) · 198 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

Known result: the Ostrowski-Taussky inequality and an upper bound for Hua's determinant integral.
Here the determinant of a complex matrix is bounded below through any positive semidefinite matrix
under twice its hermitian part. Hua's integral is given only as an upper bound, with an affine
change of the rows, in place of the exact value. Source: Ostrowski and Taussky, 1951; Hua, Harmonic
Analysis in the Classical Domains, 1963.

This file: Real Heisenberg bicharacter, Gaussian vacuum, creation and annihilation operators, Lie
algebra action. Euclidean volume normalised by Gaussian integral one; products and powers. Principal
minors: norm bound, multiplicativity, Jacobi's complementary minor theorem. Upper bound for Hua's
determinant integral; beta-type integrals.
```

**Imports**  [`Lib.General.Groups.ValuationPair`](Lib.General.md#libgeneralgroupsvaluationpair), [`Lib.General.LinearAlgebra.HaarUnique`](Lib.General.md#libgenerallinearalgebrahaarunique)

**Used by**  [`Lib.CM.Sigma.SigmaFunction`](Lib.CM.md#libcmsigmasigmafunction), [`Lib.DiscreteSeries.Haar.UnitaryNorm`](Lib.DiscreteSeries.md#libdiscreteserieshaarunitarynorm)

## Lib.General.Algebra.JetChainRule

[Source](../../GRH/src/Lib/General/Algebra/JetChainRule.lean) · 41 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

Chain rule for power series substitution; jets under linear substitution.
```

**Imports**  [`Lib.General.Algebra.ZerosCostDegree`](Lib.General.md#libgeneralalgebrazeroscostdegree), [`Lib.CM.Sigma.PadicSeriesDefs`](Lib.CM.md#libcmsigmapadicseriesdefs)

**Used by**  [`Lib.General.Algebra.DepthBounds`](Lib.General.md#libgeneralalgebradepthbounds), [`Lib.CM.LocalHeight.IntegralParameter`](Lib.CM.md#libcmlocalheightintegralparameter), [`Lib.General.Algebra.JetRename`](Lib.General.md#libgeneralalgebrajetrename)

## Lib.General.Algebra.DepthBounds

[Source](../../GRH/src/Lib/General/Algebra/DepthBounds.lean) · 65 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

A step of the proof of: Sharpness of Katz's divisibility for invariant derivatives on a CM formal
group.

This file: Coefficients of substituted p-adic series; bounds by products over columns; lowest
terms.
```

**Imports**  [`Lib.General.Algebra.JetChainRule`](Lib.General.md#libgeneralalgebrajetchainrule)

**Used by**  [`New.Curve.FormalParameter`](New.Curve.md#newcurveformalparameter)

## Lib.General.Algebra.AdicRingHomExt

[Source](../../GRH/src/Lib/General/Algebra/AdicRingHomExt.lean) · 140 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

This file: Absolutely integrally closed rings: definition and permanence; Frobenius ring map. Normed
fields over Q_p; elementary lemmas on adic separation and completeness. Ring maps to p-adically
separated rings agree if they agree on dense elements.
```

**Imports**  [`Lib.General.LinearAlgebra.Base`](Lib.General.md#libgenerallinearalgebrabase)

**Used by**  [`Lib.PadicHodge.PeriodRings.CpIntegers`](Lib.PadicHodge.md#libpadichodgeperiodringscpintegers), [`Lib.ClassField.Places.UnramifiedCharacters`](Lib.ClassField.md#libclassfieldplacesunramifiedcharacters), [`Lib.General.Algebra.SuccessiveApprox`](Lib.General.md#libgeneralalgebrasuccessiveapprox), [`Lib.CM.LocalHeight.IntegralParameter`](Lib.CM.md#libcmlocalheightintegralparameter), [`Lib.Cohomology.Etale.TestCohomology`](Lib.Cohomology.md#libcohomologyetaletestcohomology)

## Lib.General.LinearAlgebra.SubmersionZero

[Source](../../GRH/src/Lib/General/LinearAlgebra/SubmersionZero.lean) · 30 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

General lemmas of real and complex analysis (textbook or folklore).

This file: Separating forms separate U ⊗ V; ultrametric bound on Mx; vanishing via submersion.
```

**Imports**  [`Lib.General.LinearAlgebra.Base`](Lib.General.md#libgenerallinearalgebrabase)

**Used by**  [`Lib.General.LinearAlgebra.CommonEigenvectors`](Lib.General.md#libgenerallinearalgebracommoneigenvectors), [`Lib.GLn.Branching.BranchingVector`](Lib.GLn.md#libglnbranchingbranchingvector)

## Lib.General.LinearAlgebra.CommonEigenvectors

[Source](../../GRH/src/Lib/General/LinearAlgebra/CommonEigenvectors.lean) · 125 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

General lemmas of commutative and general algebra (textbook or folklore).

This file: Auerbach's lemma: basis dual to chosen forms with all forms bounded by one. Steinitz:
embeddings of a countable ring extend to field isomorphism with C. Embeddings of countable rings
into C extend to fields of continuum size. Semisimplicity by trace form, free integers, minors
criterion for linear dependence. Common eigenvectors and eigencharacters of commuting operators;
sorting by adjacent swaps.
```

**Imports**  [`Lib.General.LinearAlgebra.SubmersionZero`](Lib.General.md#libgenerallinearalgebrasubmersionzero)

**Used by**  [`Lib.General.Algebra.RingActions`](Lib.General.md#libgeneralalgebraringactions), [`Lib.Weil.Unramified.SphericalHecke`](Lib.Weil.md#libweilunramifiedsphericalhecke), [`Lib.General.LinearAlgebra.SmoothMatrices`](Lib.General.md#libgenerallinearalgebrasmoothmatrices), [`Lib.DiscreteSeries.Rigidity.HighestVectors`](Lib.DiscreteSeries.md#libdiscreteseriesrigidityhighestvectors), [`Lib.GaloisRep.Pseudocharacter.SemisimpleReps`](Lib.GaloisRep.md#libgaloisreppseudocharactersemisimplereps), [`Lib.Shimura.ThetaModuli.CutOutIdeals`](Lib.Shimura.md#libshimurathetamodulicutoutideals)

## Lib.General.Algebra.RingActions

[Source](../../GRH/src/Lib/General/Algebra/RingActions.lean) · 80 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

This file: Functoriality of adic completion; extending monoid actions to completions, localisations,
Witt vectors.
```

**Imports**  [`Lib.General.LinearAlgebra.CommonEigenvectors`](Lib.General.md#libgenerallinearalgebracommoneigenvectors)

**Used by**  [`Lib.PadicHodge.PeriodRings.CpIntegers`](Lib.PadicHodge.md#libpadichodgeperiodringscpintegers)

## Lib.General.Groups.RatModInt

[Source](../../GRH/src/Lib/General/Groups/RatModInt.lean) · 63 lines in the indexed edition

```text
General lemmas of group theory (textbook or folklore).

This file: Basic facts on Q/Z; character group of a finite abelian group.
```

**Imports**  [`Lib.ClassField.Places.LocalDefs`](Lib.ClassField.md#libclassfieldplaceslocaldefs)

**Used by**  [`Lib.General.Groups.ArtinDefs`](Lib.General.md#libgeneralgroupsartindefs), [`Lib.ClassField.GaloisCohomology.DiscreteUnits`](Lib.ClassField.md#libclassfieldgaloiscohomologydiscreteunits)

## Lib.General.Groups.ArtinDefs

[Source](../../GRH/src/Lib/General/Groups/ArtinDefs.lean) · 105 lines in the indexed edition

```text
General lemmas of group theory (textbook or folklore).

This file: Pontryagin duality for the abelianisation of a profinite group; characters separate
points. Definitions of algebraic Hecke characters and of the global Artin map.
```

**Imports**  [`Lib.General.Groups.RatModInt`](Lib.General.md#libgeneralgroupsratmodint), [`Lib.ClassField.HeckeL.EulerProduct`](Lib.ClassField.md#libclassfieldheckeleulerproduct)

**Used by**  [`Lib.ClassField.Places.LocalFrobenius`](Lib.ClassField.md#libclassfieldplaceslocalfrobenius), [`Lib.ClassField.Places.AdeleNorm`](Lib.ClassField.md#libclassfieldplacesadelenorm)

## Lib.General.Algebra.SuccessiveApprox

[Source](../../GRH/src/Lib/General/Algebra/SuccessiveApprox.lean) · 31 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

This file: Successive approximation in adically complete modules; extracting the largest power of an
element.
```

**Imports**  [`Lib.General.Algebra.AdicRingHomExt`](Lib.General.md#libgeneralalgebraadicringhomext)

**Used by**  [`Lib.PadicHodge.PeriodRings.ThetaKernel`](Lib.PadicHodge.md#libpadichodgeperiodringsthetakernel)

## Lib.General.Groups.CompactMean

[Source](../../GRH/src/Lib/General/Groups/CompactMean.lean) · 78 lines in the indexed edition

```text
General lemmas of group theory (textbook or folklore).

This file: Smooth and unitary representations; averaging projector over a compact subgroup.
```

**Imports**  [`Lib.Adelic.Hecke.ClassMean`](Lib.Adelic.md#libadelicheckeclassmean)

**Used by**  [`Lib.Adelic.Unitary.CongruenceLevel`](Lib.Adelic.md#libadelicunitarycongruencelevel)

## Lib.General.NumberTheory.UpsilonValues

[Source](../../GRH/src/Lib/General/NumberTheory/UpsilonValues.lean) · 93 lines in the indexed edition

```text
General lemmas of algebraic number theory (textbook or folklore).

Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM field
(known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

This file: Splitting character and Weil data: imaginary element, self-dual idele, inert sign. Local
values of Hecke characters, evaluation of splitting character; ideals principal in integral
adeles.
```

**Imports**  [`Lib.ClassField.HeckeCharacter.CharacterDefs`](Lib.ClassField.md#libclassfieldheckecharactercharacterdefs), [`Lib.Adelic.Unitary.CongruenceLevel`](Lib.Adelic.md#libadelicunitarycongruencelevel)

**Used by**  [`Lib.ClassField.Global.CMNorms`](Lib.ClassField.md#libclassfieldglobalcmnorms), [`Lib.Weil.Construction.AdelicHeisenberg`](Lib.Weil.md#libweilconstructionadelicheisenberg), [`Lib.Weil.Periods.FiniteBesselGroup`](Lib.Weil.md#libweilperiodsfinitebesselgroup)

## Lib.General.LinearAlgebra.ElementOfMatrix

[Source](../../GRH/src/Lib/General/LinearAlgebra/ElementOfMatrix.lean) · 12 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: The element of an adelic unitary group with a given isometric matrix.
```

**Imports**  [`Lib.Adelic.Unitary.SpaceGram`](Lib.Adelic.md#libadelicunitaryspacegram)

**Used by**  [`Lib.Weil.Construction.AdelicHeisenberg`](Lib.Weil.md#libweilconstructionadelicheisenberg)

## Lib.General.LinearAlgebra.ExpSurjective

[Source](../../GRH/src/Lib/General/LinearAlgebra/ExpSurjective.lean) · 234 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

This file: Products of principal minors of weight w: transpose, inverse, triangular laws,
analyticity. Fischer's inequality for principal minors of positive semidefinite matrices. Maximal
compact subgroup, its complexification, block diagonal part, Haar probability on K. Polar
decomposition in U(p,q); basic properties of accretive matrices. Exponential is onto K; every
element of U(p,q) is a product of two exponentials.
```

**Imports**  [`Lib.General.Analysis.HolomorphicIntegral`](Lib.General.md#libgeneralanalysisholomorphicintegral), [`Lib.DiscreteSeries.Haar.HaarMass`](Lib.DiscreteSeries.md#libdiscreteserieshaarhaarmass)

**Used by**  [`Lib.DiscreteSeries.Holomorphic.MinorEquivariance`](Lib.DiscreteSeries.md#libdiscreteseriesholomorphicminorequivariance), [`Lib.DiscreteSeries.Rigidity.AnalyticVectors`](Lib.DiscreteSeries.md#libdiscreteseriesrigidityanalyticvectors), [`Lib.Adelic.Witt.MaximalCompact`](Lib.Adelic.md#libadelicwittmaximalcompact), [`Lib.GLn.Branching.Branching`](Lib.GLn.md#libglnbranchingbranching), [`Lib.DiscreteSeries.Character.LaurentAlternants`](Lib.DiscreteSeries.md#libdiscreteseriescharacterlaurentalternants)

## Lib.General.LinearAlgebra.SmoothMatrices

[Source](../../GRH/src/Lib/General/LinearAlgebra/SmoothMatrices.lean) · 140 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

General lemmas of real and complex analysis (textbook or folklore).

This file: A twisted trace identity between commuting families transfers eigensystems. Double
counting of moves between weighted class sums gives proportional traces. Non-stationary phase:
uniform rapid Fourier decay with polynomial loss in a parameter. Smoothness of matrix operations and
exponential; global smooth extension of an analytic germ.
```

**Imports**  [`Lib.General.LinearAlgebra.CommonEigenvectors`](Lib.General.md#libgenerallinearalgebracommoneigenvectors)

**Used by**  [`Lib.DiscreteSeries.FlenstedJensen.CasimirOnPsi`](Lib.DiscreteSeries.md#libdiscreteseriesflenstedjensencasimironpsi), [`Lib.Weil.MixedModel.RapidSections`](Lib.Weil.md#libweilmixedmodelrapidsections)

## Lib.General.LinearAlgebra.BlockDiagonalDet

[Source](../../GRH/src/Lib/General/LinearAlgebra/BlockDiagonalDet.lean) · 36 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

This file: |det| of the block diagonal part of g in U(p,q) is at least (‖g‖/2)².
```

**Imports**  [`Lib.DiscreteSeries.FlenstedJensen.PsiBasic`](Lib.DiscreteSeries.md#libdiscreteseriesflenstedjensenpsibasic)

**Used by**  [`Lib.DiscreteSeries.FlenstedJensen.PsiDecay`](Lib.DiscreteSeries.md#libdiscreteseriesflenstedjensenpsidecay)

## Lib.General.LinearAlgebra.FramedCoefficient

[Source](../../GRH/src/Lib/General/LinearAlgebra/FramedCoefficient.lean) · 143 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

This file: Hilbert-Schmidt estimates, matrix logarithm and integrated Jacobi formula near the
identity. Lagrange's identity for the top coefficient, with weights at decreasing integer nodes.
Transport of the coefficient, its measure and product formula through a frame to U(J).
```

**Imports**  [`Lib.DiscreteSeries.Rigidity.KernelFixes`](Lib.DiscreteSeries.md#libdiscreteseriesrigiditykernelfixes)

**Used by**  [`New.DiscreteSeries.MinorExpansion`](New.DiscreteSeries.md#newdiscreteseriesminorexpansion)

## Lib.General.Algebra.LatticeComplement

[Source](../../GRH/src/Lib/General/Algebra/LatticeComplement.lean) · 96 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

Set-up used by: Adeles of a number field: base change, discreteness and compact quotient, modulus.

This file: Integral finite adeles of a CM field with 5040th roots of unity: adelic-ring axioms.
Adelic index of a field element equals its absolute norm (product formula). Saturation, indices,
discriminant of an orthogonal complement in a unimodular adelic lattice.
```

**Imports**  [`Lib.Adelic.Witt.MaximalCompact`](Lib.Adelic.md#libadelicwittmaximalcompact)

**Used by**  [`Lib.Weil.MixedModel.NameModulus`](Lib.Weil.md#libweilmixedmodelnamemodulus), [`Lib.SiegelWeil.Mass.TorusMajorant`](Lib.SiegelWeil.md#libsiegelweilmasstorusmajorant), [`New.Filling.GramLiouville`](New.Filling.md#newfillinggramliouville)

## Lib.General.LinearAlgebra.BlockMatrices

[Source](../../GRH/src/Lib/General/LinearAlgebra/BlockMatrices.lean) · 62 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

Set-up used by: Schrödinger and mixed models of the Weil representation; action of parabolic
subgroups.

This file: Two-block matrices: inclusion matrices, block embedding of GL_r, block-triangular
criteria.
```

**Imports**  [`Lib.Weil.Unramified.SphericalHecke`](Lib.Weil.md#libweilunramifiedsphericalhecke), [`Lib.Weil.Construction.PairDefs`](Lib.Weil.md#libweilconstructionpairdefs)

**Used by**  [`Lib.GLn.Dual.ClassSum`](Lib.GLn.md#libglndualclasssum), [`Lib.Weil.DualPair.DatumLevel`](Lib.Weil.md#libweildualpairdatumlevel), [`New.Rows.PartnerCut`](New.Rows.md#newrowspartnercut), [`Lib.GaloisRep.LocalGlobal.ParahoricTypeLabel`](Lib.GaloisRep.md#libgaloisreplocalglobalparahorictypelabel)

## Lib.General.Algebra.JetRename

[Source](../../GRH/src/Lib/General/Algebra/JetRename.lean) · 10 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

This file: The Fischer pairing is preserved by an injective renaming of the variables.
```

**Imports**  [`Lib.General.Algebra.JetChainRule`](Lib.General.md#libgeneralalgebrajetchainrule), [`Lib.Weil.Fock.EntireTheta`](Lib.Weil.md#libweilfockentiretheta)

**Used by**  [`Lib.Weil.CompactLift.BranchingPeriod`](Lib.Weil.md#libweilcompactliftbranchingperiod)

## Lib.General.Topology.LocalDefs

[Source](../../GRH/src/Lib/General/Topology/LocalDefs.lean) · 75 lines in the indexed edition

```text
General lemmas of topology (textbook or folklore).

Part of: Gauss sums of a character of the determinant over matrix rings (known result; see
Lib.Weil.GaussSum.ShearInvariance).

Set-up used by: Gauss sums of a character of the determinant over matrix rings.

This file: Schwartz-Bruhat functions, products of local fields, tame and additive characters.
```

**Imports**  [`Lib.Weil.GaussSum.LocalHomUnit`](Lib.Weil.md#libweilgausssumlocalhomunit), [`Lib.Adelic.Witt.FrameAction`](Lib.Adelic.md#libadelicwittframeaction)

**Used by**  [`Lib.General.NumberTheory.LocalProduct`](Lib.General.md#libgeneralnumbertheorylocalproduct), [`Lib.General.LinearAlgebra.PartnerAlgebra`](Lib.General.md#libgenerallinearalgebrapartneralgebra), [`New.Filling.EichlerFlag`](New.Filling.md#newfillingeichlerflag)

## Lib.General.NumberTheory.LocalProduct

[Source](../../GRH/src/Lib/General/NumberTheory/LocalProduct.lean) · 23 lines in the indexed edition

```text
General lemmas of algebraic number theory (textbook or folklore).

This file: A finite product of completions is an instance of `SemilocalField`.
```

**Imports**  [`Lib.Adelic.Adeles.AdditiveCharDefs`](Lib.Adelic.md#libadelicadelesadditivechardefs), [`Lib.General.Topology.LocalDefs`](Lib.General.md#libgeneraltopologylocaldefs)

**Used by**  [`Lib.Adelic.Adeles.ExtensionByZero`](Lib.Adelic.md#libadelicadelesextensionbyzero)

## Lib.General.LinearAlgebra.PartnerAlgebra

[Source](../../GRH/src/Lib/General/LinearAlgebra/PartnerAlgebra.lean) · 117 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

Part of: Tower property: constant term of a theta lift along an isotropic line (known result; see
Lib.SiegelWeil.Tower.LargeSideConstantTerm).

This file: Primitive matrices extend to bases; partner data and their laws under integral
matrices.
```

**Imports**  [`Lib.General.Topology.LocalDefs`](Lib.General.md#libgeneraltopologylocaldefs), [`Lib.Adelic.Witt.SpaceOperations`](Lib.Adelic.md#libadelicwittspaceoperations)

**Used by**  [`Lib.Weil.GaussSum.ShearInvariance`](Lib.Weil.md#libweilgausssumshearinvariance), [`New.Filling.BoxPartition`](New.Filling.md#newfillingboxpartition)

## Lib.General.Measure.Place

[Source](../../GRH/src/Lib/General/Measure/Place.lean) · 239 lines in the indexed edition

```text
General lemmas of measure and integration (textbook or folklore).

This file: Leray measures on hermitian quadrics disintegrate volume, uniquely, over an axiomatised
place (`Place`).
```

**Imports**  [`Lib.General.Measure.HaarModulus`](Lib.General.md#libgeneralmeasurehaarmodulus), [`Lib.DiscreteSeries.Bruhat.EichlerMaps`](Lib.DiscreteSeries.md#libdiscreteseriesbruhateichlermaps)

**Used by**  [`Lib.DiscreteSeries.Bruhat.BigCell`](Lib.DiscreteSeries.md#libdiscreteseriesbruhatbigcell)

## Lib.General.Groups.IndexOfProduct

[Source](../../GRH/src/Lib/General/Groups/IndexOfProduct.lean) · 9 lines in the indexed edition

```text
General lemmas of group theory (textbook or folklore).

This file: Index of a finite product of subgroups is the product of indices.
```

**Imports**  [`Lib.CM.Sigma.PadicSeriesDefs`](Lib.CM.md#libcmsigmapadicseriesdefs), [`Lib.DiscreteSeries.CuspKernel.BesselSchurBound`](Lib.DiscreteSeries.md#libdiscreteseriescuspkernelbesselschurbound), [`Lib.Weil.Periods.DegreeOfT`](Lib.Weil.md#libweilperiodsdegreeoft)

**Used by**  [`Lib.SiegelWeil.RallisInner.SharpData`](Lib.SiegelWeil.md#libsiegelweilrallisinnersharpdata)

## Lib.General.Groups.CyclicSubrep

[Source](../../GRH/src/Lib/General/Groups/CyclicSubrep.lean) · 28 lines in the indexed edition

```text
General lemmas of group theory (textbook or folklore).

This file: Cyclic subrepresentation of a vector; subrepresentation of smooth vectors.
```

**Imports**  [`Lib.Adelic.Unitary.CongruenceLevel`](Lib.Adelic.md#libadelicunitarycongruencelevel)

**Used by**  [`Lib.LocalGL.Iwahori.IwahoriConjugation`](Lib.LocalGL.md#liblocalgliwahoriiwahoriconjugation)

## Lib.General.Algebra.FittingDuality

[Source](../../GRH/src/Lib/General/Algebra/FittingDuality.lean) · 275 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

This file: Relative lengths, kernels and determinants over a DVR; functions cut by matrix relations.
Elementary bounds for relative lengths of Z_p-submodules: additivity, torsion layers, generators.
Fitting ideals: base change, one more relation, iterated along a triangular family. Duality over
O/p; dividing by a finite-length submodule costs its length in Fitting ideals.
```

**Imports**  [`Lib.Adelic.Witt.FrameAction`](Lib.Adelic.md#libadelicwittframeaction)

**Used by**  [`Lib.General.NumberTheory.StableLattice`](Lib.General.md#libgeneralnumbertheorystablelattice), [`Lib.General.Algebra.BlockFittingBound`](Lib.General.md#libgeneralalgebrablockfittingbound)

## Lib.General.NumberTheory.StableLattice

[Source](../../GRH/src/Lib/General/NumberTheory/StableLattice.lean) · 103 lines in the indexed edition

```text
General lemmas of algebraic number theory (textbook or folklore).

Part of: Pseudocharacters, Brauer–Nesbitt, Clifford; compact subgroups of GL_n stabilise a lattice
(known result; see Lib.GaloisRep.Pseudocharacter.FibreSum).

This file: Integer rings of finite Galois extensions of Q_ℓ: DVR, compact, directed; length versus
cardinality. Compact groups in GL_n of l-adic closure stabilise a lattice; integral characteristic
polynomials.
```

**Imports**  [`Lib.PadicHodge.PeriodRings.CpIntegers`](Lib.PadicHodge.md#libpadichodgeperiodringscpintegers), [`Lib.General.Algebra.FittingDuality`](Lib.General.md#libgeneralalgebrafittingduality)

**Used by**  [`Lib.ClassField.Places.SelmerDefs`](Lib.ClassField.md#libclassfieldplacesselmerdefs)

## Lib.General.NumberTheory.Valuation

[Source](../../GRH/src/Lib/General/NumberTheory/Valuation.lean) · 69 lines in the indexed edition

```text
General lemmas of algebraic number theory (textbook or folklore).

This file: Inertia at p fixes roots of unity of order prime to p. l-adic valuation on the algebraic
closure; normalised lengths over integer rings.
```

**Imports**  [`Lib.General.NumberTheory.QuadField`](Lib.General.md#libgeneralnumbertheoryquadfield), [`Lib.ClassField.Places.SelmerDefs`](Lib.ClassField.md#libclassfieldplacesselmerdefs)

**Used by**  [`Lib.General.Groups.ResidualIrreducibility`](Lib.General.md#libgeneralgroupsresidualirreducibility), [`Lib.PadicHodge.WachKisin.KummerChartExists`](Lib.PadicHodge.md#libpadichodgewachkisinkummerchartexists), [`New.Selmer.RootsOfUnityPoints`](New.Selmer.md#newselmerrootsofunitypoints)

## Lib.General.Groups.ResidualIrreducibility

[Source](../../GRH/src/Lib/General/Groups/ResidualIrreducibility.lean) · 39 lines in the indexed edition

```text
General lemmas of group theory (textbook or folklore).

This file: Tame pair with residually distinct conjugate eigenvalues spans all matrices of a
lattice.
```

**Imports**  [`Lib.General.NumberTheory.Valuation`](Lib.General.md#libgeneralnumbertheoryvaluation)

**Used by**  [`Lib.PadicHodge.WachKisin.KummerChart`](Lib.PadicHodge.md#libpadichodgewachkisinkummerchart)

## Lib.General.Geometry.ReducedClosure

[Source](../../GRH/src/Lib/General/Geometry/ReducedClosure.lean) · 123 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

This file: Line bundles as cocycles of functions on ring-valued points; sections, frames. Dense
complex points, reduced closure, lifting maps into closed subschemes.
```

**Imports**  [`Lib.General.LinearAlgebra.Base`](Lib.General.md#libgenerallinearalgebrabase)

**Used by**  [`Lib.General.Geometry.PointFunctions`](Lib.General.md#libgeneralgeometrypointfunctions), [`Lib.Shimura.ThetaNormality.NormalGeneration`](Lib.Shimura.md#libshimurathetanormalitynormalgeneration)

## Lib.General.Geometry.PointFunctions

[Source](../../GRH/src/Lib/General/Geometry/PointFunctions.lean) · 126 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

This file: Regular functions via functor of points: evaluation, gluing, fpqc descent of
functions.
```

**Imports**  [`Lib.General.Geometry.ReducedClosure`](Lib.General.md#libgeneralgeometryreducedclosure)

**Used by**  [`Lib.General.Geometry.ProjectiveSpace`](Lib.General.md#libgeneralgeometryprojectivespace)

## Lib.General.Geometry.ProjectiveSpace

[Source](../../GRH/src/Lib/General/Geometry/ProjectiveSpace.lean) · 297 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

This file: Picard group of a scheme, pull-back, fpqc descent of sections and frames. Projective
space over Z, O(1), linear systems, maps to projective space, projective embeddings.
```

**Imports**  [`Lib.General.Geometry.PointFunctions`](Lib.General.md#libgeneralgeometrypointfunctions)

**Used by**  [`Lib.General.Geometry.TensorPowers`](Lib.General.md#libgeneralgeometrytensorpowers)

## Lib.General.Geometry.TensorPowers

[Source](../../GRH/src/Lib/General/Geometry/TensorPowers.lean) · 99 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

This file: Projective embeddings by linear systems: properness, closed immersions, Segre, affine
charts. Tensor products and powers of line bundles; Segre and Veronese embeddings.
```

**Imports**  [`Lib.General.Geometry.ProjectiveSpace`](Lib.General.md#libgeneralgeometryprojectivespace)

**Used by**  [`Lib.Shimura.AbelianScheme.KernelRing`](Lib.Shimura.md#libshimuraabelianschemekernelring)

## Lib.General.Geometry.SeparatingPoints

[Source](../../GRH/src/Lib/General/Geometry/SeparatingPoints.lean) · 84 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

This file: Very general point of a holomorphic family by Baire; countable residue fields.
Schematically dense complex points determine functions, morphisms and maps to projective space.
```

**Imports**  [`Lib.Shimura.Uniformisation.HolomorphicFamily`](Lib.Shimura.md#libshimurauniformisationholomorphicfamily)

**Used by**  [`Lib.Shimura.AbelianScheme.Specialisation`](Lib.Shimura.md#libshimuraabelianschemespecialisation), [`Lib.General.Geometry.SmoothnessCriterion`](Lib.General.md#libgeneralgeometrysmoothnesscriterion)

## Lib.General.Algebra.TangentNakayama

[Source](../../GRH/src/Lib/General/Algebra/TangentNakayama.lean) · 25 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).
```

**Imports**  [`Lib.General.Analysis.ZpowSum`](Lib.General.md#libgeneralanalysiszpowsum)

**Used by**  [`Lib.General.Geometry.ConstantFunctions`](Lib.General.md#libgeneralgeometryconstantfunctions), [`Lib.General.Algebra.CechDescent`](Lib.General.md#libgeneralalgebracechdescent)

## Lib.General.Geometry.ConstantFunctions

[Source](../../GRH/src/Lib/General/Geometry/ConstantFunctions.lean) · 62 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
result; see Lib.Shimura.AbelianScheme.ThetaFamily).

This file: Locus where a point lies in a closed subscheme is an ideal. fpqc descent: a functional
relation total on a cover is a morphism. Global functions on a base-changed abelian variety are
constant on fibres.
```

**Imports**  [`Lib.General.Algebra.TangentNakayama`](Lib.General.md#libgeneralalgebratangentnakayama), [`Lib.Shimura.AbelianScheme.KernelRing`](Lib.Shimura.md#libshimuraabelianschemekernelring)

**Used by**  [`Lib.Shimura.ThetaGroup.SectionLifts`](Lib.Shimura.md#libshimurathetagroupsectionlifts), [`Lib.General.Geometry.ProperSchemes`](Lib.General.md#libgeneralgeometryproperschemes)

## Lib.General.Geometry.SmoothnessCriterion

[Source](../../GRH/src/Lib/General/Geometry/SmoothnessCriterion.lean) · 87 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

This file: Smoothness from a tangent bound and an immersed generic holomorphic family.
```

**Imports**  [`Lib.General.Geometry.SeparatingPoints`](Lib.General.md#libgeneralgeometryseparatingpoints)

**Used by**  [`Lib.General.Geometry.Lefschetz`](Lib.General.md#libgeneralgeometrylefschetz)

## Lib.General.Geometry.LocalTerms

[Source](../../GRH/src/Lib/General/Geometry/LocalTerms.lean) · 96 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

Part of: Half of the holomorphic Lefschetz (Woods Hole) formula for h-forms and correspondences
(known result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Functor of points on k-algebras; module-valued coefficient functors with scalar action.
Global functions on the projective line are constants (polynomials in X and 1/X). Points, tangent
polynomial at a coincidence, null local terms, congruence relation, Galois coverings.
```

**Imports**  [`Lib.Cohomology.Etale.Functoriality`](Lib.Cohomology.md#libcohomologyetalefunctoriality)

**Used by**  [`Lib.Shimura.Uniformisation.RiemannFormAdelic`](Lib.Shimura.md#libshimurauniformisationriemannformadelic), [`Lib.Cohomology.Etale.Partitions`](Lib.Cohomology.md#libcohomologyetalepartitions), [`Lib.PadicComparison.Crystalline.CrystallineTests`](Lib.PadicComparison.md#libpadiccomparisoncrystallinecrystallinetests)

## Lib.General.Geometry.Lefschetz

[Source](../../GRH/src/Lib/General/Geometry/Lefschetz.lean) · 268 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

Part of: Transfer of eigensystems between inner forms of a unitary group differing at a real place
(known result; see Lib.Shimura.Transfer.PELDataExistence).

This file: Reduced closures of points; free finite group actions are étale; Galois covers
generically smooth. Lefschetz local terms of Hecke correspondences rewritten as a sum over marked
pairs.
```

**Imports**  [`Lib.Shimura.Deformation.DrinfeldLifting`](Lib.Shimura.md#libshimuradeformationdrinfeldlifting), [`Lib.General.Geometry.SmoothnessCriterion`](Lib.General.md#libgeneralgeometrysmoothnesscriterion), [`Lib.Shimura.TraceFormula.MarkedEqDefinite`](Lib.Shimura.md#libshimuratraceformulamarkedeqdefinite)

**Used by**  [`Lib.Shimura.Transfer.PELDataExistence`](Lib.Shimura.md#libshimuratransferpeldataexistence), [`Lib.Cohomology.PointClass.GaloisRep`](Lib.Cohomology.md#libcohomologypointclassgaloisrep), [`Lib.Shimura.IntegralModel.UniversalPoints`](Lib.Shimura.md#libshimuraintegralmodeluniversalpoints)

## Lib.General.Algebra.CechDescent

[Source](../../GRH/src/Lib/General/Algebra/CechDescent.lean) · 213 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Long exact sequences of abelian groups, their morphisms and the shift. Long exact Ext
sequences, four and five lemmas for ladders. Dévissage for maps of delta-functors; Čech descent of
bijectivity, step by step.
```

**Imports**  [`Lib.General.Algebra.TangentNakayama`](Lib.General.md#libgeneralalgebratangentnakayama), [`Lib.Cohomology.Hodge.WitnessCocycles`](Lib.Cohomology.md#libcohomologyhodgewitnesscocycles)

**Used by**  [`Lib.General.Algebra.DisjointUnions`](Lib.General.md#libgeneralalgebradisjointunions), [`Lib.Cohomology.Etale.FilteredColimits`](Lib.Cohomology.md#libcohomologyetalefilteredcolimits)

## Lib.General.Algebra.DisjointUnions

[Source](../../GRH/src/Lib/General/Algebra/DisjointUnions.lean) · 17 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).
```

**Imports**  [`Lib.General.Algebra.CechDescent`](Lib.General.md#libgeneralalgebracechdescent)

**Used by**  [`Lib.Cohomology.Etale.BijectiveComparisons`](Lib.Cohomology.md#libcohomologyetalebijectivecomparisons)

## Lib.General.Geometry.OpenSubfunctors

[Source](../../GRH/src/Lib/General/Geometry/OpenSubfunctors.lean) · 158 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

This file: Functor-of-points basics: open and separated subfunctors, étale charts, atlases,
complements of points.
```

**Imports**  [`Lib.Cohomology.Hodge.CupProduct`](Lib.Cohomology.md#libcohomologyhodgecupproduct), [`Lib.Cohomology.Etale.ClosedClasses`](Lib.Cohomology.md#libcohomologyetaleclosedclasses)

**Used by**  [`Lib.PadicComparison.Descent.TestCover`](Lib.PadicComparison.md#libpadiccomparisondescenttestcover), [`Lib.Cohomology.Etale.GluingWithSupports`](Lib.Cohomology.md#libcohomologyetalegluingwithsupports)

## Lib.General.Algebra.MultivariateHensel

[Source](../../GRH/src/Lib/General/Algebra/MultivariateHensel.lean) · 22 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

This file: Multivariable Hensel lemma over an absolutely integrally closed local domain.
```

**Imports**  [`Lib.Cohomology.Etale.TestRings`](Lib.Cohomology.md#libcohomologyetaletestrings)

**Used by**  [`Lib.PadicComparison.Descent.ReductionModP`](Lib.PadicComparison.md#libpadiccomparisondescentreductionmodp)

## Lib.General.Algebra.TensorCohomology

[Source](../../GRH/src/Lib/General/Algebra/TensorCohomology.lean) · 70 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

This file: Flat change of coefficients in Ext cohomology is a map of delta-functors.
```

**Imports**  [`Lib.Cohomology.Etale.BijectiveComparisons`](Lib.Cohomology.md#libcohomologyetalebijectivecomparisons), [`Lib.PadicComparison.Descent.ReductionModP`](Lib.PadicComparison.md#libpadiccomparisondescentreductionmodp)

**Used by**  [`Lib.Cohomology.Etale.ConnectedComponents`](Lib.Cohomology.md#libcohomologyetaleconnectedcomponents)

## Lib.General.Geometry.EtaleCharts

[Source](../../GRH/src/Lib/General/Geometry/EtaleCharts.lean) · 202 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

This file: Charts with étale coordinates on functors: lifting criterion, shrinking, products,
intersections, atlases.
```

**Imports**  [`Lib.Cohomology.Etale.GluingWithSupports`](Lib.Cohomology.md#libcohomologyetalegluingwithsupports)

**Used by**  [`Lib.Cohomology.Hodge.HodgeSite`](Lib.Cohomology.md#libcohomologyhodgehodgesite), [`Lib.Cohomology.PointClass.LocusEquations`](Lib.Cohomology.md#libcohomologypointclasslocusequations)

## Lib.General.Geometry.ProperSchemes

[Source](../../GRH/src/Lib/General/Geometry/ProperSchemes.lean) · 38 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: A proper scheme has closed diagonal and valuative lifting from one affine atlas.
```

**Imports**  [`Lib.General.Geometry.ConstantFunctions`](Lib.General.md#libgeneralgeometryconstantfunctions), [`Lib.Cohomology.ProperBaseChange.ProperBaseChange`](Lib.Cohomology.md#libcohomologyproperbasechangeproperbasechange)

**Used by**  [`Lib.Cohomology.ProperBaseChange.FieldExtension`](Lib.Cohomology.md#libcohomologyproperbasechangefieldextension), [`Lib.General.Geometry.ProperAtlas`](Lib.General.md#libgeneralgeometryproperatlas)

## Lib.General.Geometry.ProperAtlas

[Source](../../GRH/src/Lib/General/Geometry/ProperAtlas.lean) · 60 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

Part of: Primitive comparison theorem and period isomorphism (known result; see
Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology).

This file: Smooth proper schemes are separated functors with finite étale atlases and affine
covers.
```

**Imports**  [`Lib.Cohomology.Hodge.HodgeSite`](Lib.Cohomology.md#libcohomologyhodgehodgesite), [`Lib.General.Geometry.ProperSchemes`](Lib.General.md#libgeneralgeometryproperschemes)

**Used by**  [`Lib.Cohomology.PointClass.HomogeneousCoords`](Lib.Cohomology.md#libcohomologypointclasshomogeneouscoords), [`Lib.General.Geometry.ChartedSchemes`](Lib.General.md#libgeneralgeometrychartedschemes)

## Lib.General.Geometry.ChartedSchemes

[Source](../../GRH/src/Lib/General/Geometry/ChartedSchemes.lean) · 25 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

Part of: Faltings' toric towers and their Koszul complexes (known result; see
Lib.PadicComparison.ToricTower.CrystallineLines).

This file: Bijectivity of a comparison defines a closed class; charted schemes (`IsCharted`).
```

**Imports**  [`Lib.General.Geometry.ProperAtlas`](Lib.General.md#libgeneralgeometryproperatlas), [`Lib.PadicComparison.Descent.AlmostAcyclic`](Lib.PadicComparison.md#libpadiccomparisondescentalmostacyclic)

**Used by**  [`Lib.Cohomology.SmoothBaseChange.SmoothBaseChange`](Lib.Cohomology.md#libcohomologysmoothbasechangesmoothbasechange), [`Lib.PadicComparison.Crystalline.CrystallineEtale`](Lib.PadicComparison.md#libpadiccomparisoncrystallinecrystallineetale), [`Lib.Cohomology.Hodge.DepthVanishing`](Lib.Cohomology.md#libcohomologyhodgedepthvanishing)

## Lib.General.Geometry.SerreSaturation

[Source](../../GRH/src/Lib/General/Geometry/SerreSaturation.lean) · 65 lines in the indexed edition

```text
General lemmas of algebraic geometry (textbook or folklore).

This file: Serre: sections of high powers of a very ample bundle are forms.
```

**Imports**  [`Lib.Shimura.ThetaNormality.NormalGeneration`](Lib.Shimura.md#libshimurathetanormalitynormalgeneration), [`Lib.Shimura.ThetaGroup.ThetaStructure`](Lib.Shimura.md#libshimurathetagroupthetastructure)

**Used by**  [`Lib.Shimura.Uniformisation.AppellHumbert`](Lib.Shimura.md#libshimurauniformisationappellhumbert)

## Lib.General.NumberTheory.FundamentalDomains

[Source](../../GRH/src/Lib/General/NumberTheory/FundamentalDomains.lean) · 68 lines in the indexed edition

```text
General lemmas of algebraic number theory (textbook or folklore).

Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus (known
result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Fundamental domains and covolumes of adelic lattices; box domain for filtered discrete
subgroups.
```

**Imports**  [`Lib.Shimura.Uniformisation.PeriodLattice`](Lib.Shimura.md#libshimurauniformisationperiodlattice)

**Used by**  [`New.Filling.UnipotentCovolume`](New.Filling.md#newfillingunipotentcovolume)

## Lib.General.Algebra.BlockFittingBound

[Source](../../GRH/src/Lib/General/Algebra/BlockFittingBound.lean) · 28 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

This file: Fitting ideal bounded by a length over a DVR, through a matrix algebra quotient.
```

**Imports**  [`Lib.General.Algebra.GeneralisedIndex`](Lib.General.md#libgeneralalgebrageneralisedindex), [`Lib.General.Algebra.FittingDuality`](Lib.General.md#libgeneralalgebrafittingduality), [`Lib.CM.LocalHeight.IsogenyIntegrality`](Lib.CM.md#libcmlocalheightisogenyintegrality)

**Used by**  [`New.Selmer.RibetFirstOrder`](New.Selmer.md#newselmerribetfirstorder)
