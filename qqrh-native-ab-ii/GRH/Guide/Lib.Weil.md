# Lib.Weil

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## Lib.Weil.Construction.SubmoduleNormedSpace

[Source](../../GRH/src/Lib/Weil/Construction/SubmoduleNormedSpace.lean) · 52 lines in the indexed edition

```text
Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Elementary identities for the Heisenberg bicharacter and the vacuum function. Heisenberg
representation twisted by a group element preserving the cocycle. Shortcut instance: a complex
subspace of a normed space is normed.
```

**Imports**  [`Lib.General.Groups.ValuationPair`](Lib.General.md#libgeneralgroupsvaluationpair)

**Used by**  [`Lib.Adelic.QuotientMeasure.PeriodicMean`](Lib.Adelic.md#libadelicquotientmeasureperiodicmean), [`Lib.Weil.Construction.Model`](Lib.Weil.md#libweilconstructionmodel)

## Lib.Weil.DualPair.Kronecker

[Source](../../GRH/src/Lib/Weil/DualPair/Kronecker.lean) · 27 lines in the indexed edition

```text
Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

This file: The Kronecker product map U(S)×U(T) → unitary group of Hom(S,T).
```

**Imports**  [`Lib.General.LinearAlgebra.ExtendColumns`](Lib.General.md#libgenerallinearalgebraextendcolumns)

**Used by**  [`Lib.Adelic.Adeles.AdelicModulus`](Lib.Adelic.md#libadelicadelesadelicmodulus), [`Lib.Weil.Fock.OscillatorPair`](Lib.Weil.md#libweilfockoscillatorpair)

## Lib.Weil.GaussSum.LocalHomUnit

[Source](../../GRH/src/Lib/Weil/GaussSum/LocalHomUnit.lean) · 149 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

Part of: Gauss sums of a character of the determinant over matrix rings (known result; see
Lib.Weil.GaussSum.ShearInvariance).

This file: Finite Fourier inversion on matrices; Gauss sums of primitive determinant characters.
GL_n transitive on unimodular vectors, index of stabiliser; iterated composition of maps. Iterated
tensor products, pure tensors, multilinear extension of a composite of maps. Local ring
homomorphisms reflect invertibility of matrices.
```

**Imports**  [`Lib.General.LinearAlgebra.AdelicRingDefs`](Lib.General.md#libgenerallinearalgebraadelicringdefs)

**Used by**  [`Lib.Adelic.Unitary.SpaceGram`](Lib.Adelic.md#libadelicunitaryspacegram), [`Lib.General.Topology.LocalDefs`](Lib.General.md#libgeneraltopologylocaldefs), [`New.Exchange.TriangleNorms`](New.Exchange.md#newexchangetrianglenorms)

## Lib.Weil.Construction.GaussSumSign

[Source](../../GRH/src/Lib/Weil/Construction/GaussSumSign.lean) · 23 lines in the indexed edition

```text
Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Sign of a Gauss sum fixed modulo 4 by orbits of order four.
```

**Imports**  [`Lib.Adelic.Unitary.SpaceGram`](Lib.Adelic.md#libadelicunitaryspacegram)

**Used by**  [`Lib.General.Algebra.InertResidue`](Lib.General.md#libgeneralalgebrainertresidue)

## Lib.Weil.Unramified.HeckeGL

[Source](../../GRH/src/Lib/Weil/Unramified/HeckeGL.lean) · 193 lines in the indexed edition

```text
Part of: Commutativity of the spherical Hecke algebra of GL_n; Eichler commutation relation
(known result; see Lib.General.LinearAlgebra.ColumnLattices).

This file: Cosets of minuscule Hecke operators of GL_n indexed by residue subspaces; local
congruence groups.
```

**Imports**  [`Lib.Adelic.Unitary.CongruenceLevel`](Lib.Adelic.md#libadelicunitarycongruencelevel), [`Lib.Adelic.Adeles.AdelicModulus`](Lib.Adelic.md#libadelicadelesadelicmodulus)

**Used by**  [`Lib.Weil.Unramified.SphericalHecke`](Lib.Weil.md#libweilunramifiedsphericalhecke), [`Lib.Weil.Construction.FiniteMultiplier`](Lib.Weil.md#libweilconstructionfinitemultiplier)

## Lib.Weil.Unramified.SphericalHecke

[Source](../../GRH/src/Lib/Weil/Unramified/SphericalHecke.lean) · 252 lines in the indexed edition

```text
Part of: Commutativity of the spherical Hecke algebra of GL_n; Eichler commutation relation
(known result; see Lib.General.LinearAlgebra.ColumnLattices).

This file: Spherical Hecke operators at split places commute, are adjoint, and are simultaneously
diagonalisable. Weights, Hecke polynomials, eigenforms, labels and expected Hodge-Tate jumps. Hecke
polynomial at a split place, as operator; spherical eigenvectors. Lifts of finite reductions to K;
action of normalising finite group on level vectors.
```

**Imports**  [`Lib.General.LinearAlgebra.CommonEigenvectors`](Lib.General.md#libgenerallinearalgebracommoneigenvectors), [`Lib.Weil.Unramified.HeckeGL`](Lib.Weil.md#libweilunramifiedheckegl)

**Used by**  [`Lib.GaloisRep.Main.LocalEmbedding`](Lib.GaloisRep.md#libgaloisrepmainlocalembedding), [`Lib.General.LinearAlgebra.BlockMatrices`](Lib.General.md#libgenerallinearalgebrablockmatrices), [`Lib.Adelic.CuspForms.SmoothFormPairing`](Lib.Adelic.md#libadeliccuspformssmoothformpairing), [`Lib.Adelic.CuspForms.HeckePolyEval`](Lib.Adelic.md#libadeliccuspformsheckepolyeval), [`Lib.Shimura.HeckeTower.GroupRingOperators`](Lib.Shimura.md#libshimurahecketowergroupringoperators)

## Lib.Weil.Construction.AdelicHeisenberg

[Source](../../GRH/src/Lib/Weil/Construction/AdelicHeisenberg.lean) · 21 lines in the indexed edition

```text
Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Adelic vacuum function and Heisenberg cocycle of the standard hermitian form.
```

**Imports**  [`Lib.General.NumberTheory.UpsilonValues`](Lib.General.md#libgeneralnumbertheoryupsilonvalues), [`Lib.Adelic.Adeles.AdeleSelfDual`](Lib.Adelic.md#libadelicadelesadeleselfdual), [`Lib.General.LinearAlgebra.ElementOfMatrix`](Lib.General.md#libgenerallinearalgebraelementofmatrix)

**Used by**  [`Lib.Weil.Construction.FiniteHeisenberg`](Lib.Weil.md#libweilconstructionfiniteheisenberg)

## Lib.Weil.Construction.FiniteHeisenberg

[Source](../../GRH/src/Lib/Weil/Construction/FiniteHeisenberg.lean) · 79 lines in the indexed edition

```text
Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Finite adelic Heisenberg group, self-dual lattice, additive character, semicharacter and
vacuum.
```

**Imports**  [`Lib.Weil.Construction.AdelicHeisenberg`](Lib.Weil.md#libweilconstructionadelicheisenberg)

**Used by**  [`Lib.Weil.Construction.FiniteVacuum`](Lib.Weil.md#libweilconstructionfinitevacuum)

## Lib.Weil.Construction.FiniteVacuum

[Source](../../GRH/src/Lib/Weil/Construction/FiniteVacuum.lean) · 77 lines in the indexed edition

```text
Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Self-dual lattice gives a vacuum for the finite Heisenberg group (lattice model).
```

**Imports**  [`Lib.Weil.Construction.FiniteHeisenberg`](Lib.Weil.md#libweilconstructionfiniteheisenberg)

**Used by**  [`Lib.Weil.Construction.FiniteMultiplier`](Lib.Weil.md#libweilconstructionfinitemultiplier), [`Lib.Weil.MixedModel.AdelicSum`](Lib.Weil.md#libweilmixedmodeladelicsum), [`Lib.SiegelWeil.Mass.TorusMajorant`](Lib.SiegelWeil.md#libsiegelweilmasstorusmajorant)

## Lib.Weil.Construction.FiniteMultiplier

[Source](../../GRH/src/Lib/Weil/Construction/FiniteMultiplier.lean) · 196 lines in the indexed edition

```text
Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Finite multiplier of the splitting through saturating matrices; multiplicativity, phase,
lattice index.
```

**Imports**  [`Lib.Weil.Unramified.HeckeGL`](Lib.Weil.md#libweilunramifiedheckegl), [`Lib.Adelic.Witt.SpaceOperations`](Lib.Adelic.md#libadelicwittspaceoperations), [`Lib.Weil.Construction.FiniteVacuum`](Lib.Weil.md#libweilconstructionfinitevacuum)

**Used by**  [`Lib.Weil.Construction.ThetaFunctional`](Lib.Weil.md#libweilconstructionthetafunctional)

## Lib.Weil.Construction.Model

[Source](../../GRH/src/Lib/Weil/Construction/Model.lean) · 235 lines in the indexed edition

```text
Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: L¹ (Feichtinger) space of vacuum coefficients, Heisenberg representation, reproducing
formula, Schur's lemma.
```

**Imports**  [`Lib.Weil.Construction.SubmoduleNormedSpace`](Lib.Weil.md#libweilconstructionsubmodulenormedspace), [`Lib.General.LinearAlgebra.HaarUnique`](Lib.General.md#libgenerallinearalgebrahaarunique)

**Used by**  [`Lib.Weil.Construction.WeilOperators`](Lib.Weil.md#libweilconstructionweiloperators)

## Lib.Weil.Construction.WeilOperators

[Source](../../GRH/src/Lib/Weil/Construction/WeilOperators.lean) · 85 lines in the indexed edition

```text
Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Abstract Weil operators on vacuum coefficients: cocycle, unitarity, intertwining of
Heisenberg action, continuity.
```

**Imports**  [`Lib.Weil.Construction.Model`](Lib.Weil.md#libweilconstructionmodel)

**Used by**  [`Lib.Weil.Construction.OrthogonalSum`](Lib.Weil.md#libweilconstructionorthogonalsum)

## Lib.Weil.Construction.OrthogonalSum

[Source](../../GRH/src/Lib/Weil/Construction/OrthogonalSum.lean) · 118 lines in the indexed edition

```text
Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Tensor products of Heisenberg vacuum models; Wiener amalgam bound for coefficients.
```

**Imports**  [`Lib.Weil.Construction.WeilOperators`](Lib.Weil.md#libweilconstructionweiloperators)

**Used by**  [`Lib.Weil.Fock.FockAction`](Lib.Weil.md#libweilfockfockaction)

## Lib.Weil.Fock.FockVacuum

[Source](../../GRH/src/Lib/Weil/Fock/FockVacuum.lean) · 64 lines in the indexed edition

```text
Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known
result; see Lib.Weil.Fock.OscillatorPair).

This file: Sign projections, real multiplier as conjugate determinant of negative block, its norm
bound. The Gaussian is a reproducing vacuum; integrability and polynomial growth bounds.
```

**Imports**  [`Lib.DiscreteSeries.Haar.UnitaryNorm`](Lib.DiscreteSeries.md#libdiscreteserieshaarunitarynorm)

**Used by**  [`Lib.Weil.Fock.FockAction`](Lib.Weil.md#libweilfockfockaction)

## Lib.Weil.Fock.FockAction

[Source](../../GRH/src/Lib/Weil/Fock/FockAction.lean) · 47 lines in the indexed edition

```text
Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known
result; see Lib.Weil.Fock.OscillatorPair).

This file: Cocycle identity for U(p,q): oscillator representation splits, by a complex Gaussian
determinant.
```

**Imports**  [`Lib.General.Measure.HaarModulus`](Lib.General.md#libgeneralmeasurehaarmodulus), [`Lib.Weil.Construction.OrthogonalSum`](Lib.Weil.md#libweilconstructionorthogonalsum), [`Lib.Weil.Fock.FockVacuum`](Lib.Weil.md#libweilfockfockvacuum)

**Used by**  [`Lib.Weil.Fock.FockTensor`](Lib.Weil.md#libweilfockfocktensor)

## Lib.Weil.Fock.FockTensor

[Source](../../GRH/src/Lib/Weil/Fock/FockTensor.lean) · 192 lines in the indexed edition

```text
Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known
result; see Lib.Weil.Fock.OscillatorPair).

This file: L1 Fock space, polynomial vectors, derivative of the Heisenberg action on them. Transport
of the coefficient model along linear or conjugate-linear isomorphisms. Tensor products of Fock
vectors and block diagonal action over places.
```

**Imports**  [`Lib.General.Analysis.HolomorphicIntegral`](Lib.General.md#libgeneralanalysisholomorphicintegral), [`Lib.Weil.Fock.FockAction`](Lib.Weil.md#libweilfockfockaction)

**Used by**  [`Lib.Weil.MixedModel.AdelicSum`](Lib.Weil.md#libweilmixedmodeladelicsum), [`Lib.Weil.Fock.MixedFockModel`](Lib.Weil.md#libweilfockmixedfockmodel)

## Lib.Weil.MixedModel.AdelicSum

[Source](../../GRH/src/Lib/Weil/MixedModel/AdelicSum.lean) · 265 lines in the indexed edition

```text
Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: Schwartz–Bruhat functions at split places, Schrödinger action, spanned by translates of
the lattice indicator. Adelic Heisenberg datum with vacuum splits as real part plus finite part.
```

**Imports**  [`Lib.Weil.Construction.FiniteVacuum`](Lib.Weil.md#libweilconstructionfinitevacuum), [`Lib.Weil.Fock.FockTensor`](Lib.Weil.md#libweilfockfocktensor)

**Used by**  [`Lib.Weil.Construction.ThetaFunctional`](Lib.Weil.md#libweilconstructionthetafunctional), [`Lib.Adelic.Adeles.ExtensionByZero`](Lib.Adelic.md#libadelicadelesextensionbyzero)

## Lib.Weil.Construction.ThetaFunctional

[Source](../../GRH/src/Lib/Weil/Construction/ThetaFunctional.lean) · 276 lines in the indexed edition

```text
Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: The finite-adelic cocycle of the Weil operators written as a finite Gauss sum. Finite
cocycle is trivial: metaplectic cover splits over the finite-adelic unitary group. Adelic
multiplier, vacuum measure; the cocycle is trivial on the adelic unitary group. Existence and
uniqueness of the invariant theta functional; Poisson-type sum over rational points.
```

**Imports**  [`Lib.Weil.Construction.FiniteMultiplier`](Lib.Weil.md#libweilconstructionfinitemultiplier), [`Lib.Adelic.Unitary.SpaceBasic`](Lib.Adelic.md#libadelicunitaryspacebasic), [`Lib.Weil.MixedModel.AdelicSum`](Lib.Weil.md#libweilmixedmodeladelicsum)

**Used by**  [`Lib.Weil.Construction.PairDefs`](Lib.Weil.md#libweilconstructionpairdefs), [`Lib.Weil.MixedModel.HyperbolicSpace`](Lib.Weil.md#libweilmixedmodelhyperbolicspace)

## Lib.Weil.Construction.PairDefs

[Source](../../GRH/src/Lib/Weil/Construction/PairDefs.lean) · 293 lines in the indexed edition

```text
Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

This file: Space of data, Heisenberg and Weil operators, vacuum, theta functional, projections.
Heisenberg law, unitarity, continuity, vacuum coefficients, theta product formula for the Weil
representation. Space of maps between hermitian spaces, Weil action of the pair, theta kernel.
```

**Imports**  [`Lib.DiscreteSeries.Theta.OscillatorDefs`](Lib.DiscreteSeries.md#libdiscreteseriesthetaoscillatordefs), [`Lib.Weil.Construction.ThetaFunctional`](Lib.Weil.md#libweilconstructionthetafunctional)

**Used by**  [`Lib.ClassField.HeckeCharacter.SplittingCharOnU1`](Lib.ClassField.md#libclassfieldheckecharactersplittingcharonu1), [`Lib.Weil.Construction.Projections`](Lib.Weil.md#libweilconstructionprojections), [`Lib.Weil.Construction.DataProduct`](Lib.Weil.md#libweilconstructiondataproduct), [`Lib.General.LinearAlgebra.BlockMatrices`](Lib.General.md#libgenerallinearalgebrablockmatrices)

## Lib.Weil.Fock.MixedFockModel

[Source](../../GRH/src/Lib/Weil/Fock/MixedFockModel.lean) · 155 lines in the indexed edition

```text
Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known
result; see Lib.Weil.Fock.OscillatorPair).

Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: Weighted moments on Fock data; polynomial vectors dense in all moment norms. Mixed
Schrödinger–Fock model; rapid decay of mixed functions in weighted moment norms.
```

**Imports**  [`Lib.Weil.Fock.FockTensor`](Lib.Weil.md#libweilfockfocktensor)

**Used by**  [`Lib.Weil.Fock.FockHarmonicCoeff`](Lib.Weil.md#libweilfockfockharmoniccoeff), [`Lib.Weil.MixedModel.RapidSections`](Lib.Weil.md#libweilmixedmodelrapidsections)

## Lib.Weil.Fock.FockHarmonicCoeff

[Source](../../GRH/src/Lib/Weil/Fock/FockHarmonicCoeff.lean) · 125 lines in the indexed edition

```text
Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known
result; see Lib.Weil.Fock.OscillatorPair).

This file: Functional bounded by its small-shift differences decays as any power of the shift. Fock
inner product equals Fischer product; polynomials dense; intertwining relations for coefficients.
Matrix coefficients of the oscillator representation between harmonic polynomials.
```

**Imports**  [`Lib.GLn.SchurModule.Nabla`](Lib.GLn.md#libglnschurmodulenabla), [`Lib.DiscreteSeries.CuspKernel.CircleMean`](Lib.DiscreteSeries.md#libdiscreteseriescuspkernelcirclemean), [`Lib.DiscreteSeries.Theta.OscillatorDefs`](Lib.DiscreteSeries.md#libdiscreteseriesthetaoscillatordefs), [`Lib.Weil.Fock.MixedFockModel`](Lib.Weil.md#libweilfockmixedfockmodel)

**Used by**  [`Lib.Weil.Construction.Projections`](Lib.Weil.md#libweilconstructionprojections), [`Lib.Weil.Fock.OscillatorPair`](Lib.Weil.md#libweilfockoscillatorpair)

## Lib.Weil.Construction.Projections

[Source](../../GRH/src/Lib/Weil/Construction/Projections.lean) · 216 lines in the indexed edition

```text
Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Lattice vacuum projections at finite places and their interaction with the Weil
action.
```

**Imports**  [`Lib.Weil.Construction.PairDefs`](Lib.Weil.md#libweilconstructionpairdefs), [`Lib.Weil.Fock.FockHarmonicCoeff`](Lib.Weil.md#libweilfockfockharmoniccoeff)

**Used by**  [`Lib.Weil.MixedModel.Names`](Lib.Weil.md#libweilmixedmodelnames), [`Lib.Weil.Fock.RealData`](Lib.Weil.md#libweilfockrealdata)

## Lib.Weil.MixedModel.Names

[Source](../../GRH/src/Lib/Weil/MixedModel/Names.lean) · 103 lines in the indexed edition

```text
Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: Schrödinger model at split places embedded in the vacuum model: Heisenberg action, inner
products.
```

**Imports**  [`Lib.Weil.Construction.Projections`](Lib.Weil.md#libweilconstructionprojections)

**Used by**  [`Lib.Weil.MixedModel.NameWeilAction`](Lib.Weil.md#libweilmixedmodelnameweilaction), [`Lib.Weil.MixedModel.NameModulus`](Lib.Weil.md#libweilmixedmodelnamemodulus)

## Lib.Weil.Fock.RealData

[Source](../../GRH/src/Lib/Weil/Fock/RealData.lean) · 20 lines in the indexed edition

```text
Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known
result; see Lib.Weil.Fock.OscillatorPair).
```

**Imports**  [`Lib.Weil.Construction.Projections`](Lib.Weil.md#libweilconstructionprojections)

**Used by**  [`Lib.Weil.Fock.EntireTheta`](Lib.Weil.md#libweilfockentiretheta)

## Lib.Weil.Construction.DataProduct

[Source](../../GRH/src/Lib/Weil/Construction/DataProduct.lean) · 113 lines in the indexed edition

```text
Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

Part of: Adelic points of unitary groups, levels and Haar measures (known result; see
Lib.Adelic.Reduction.MinkowskiSecond).

This file: Standard spaces, Taylor series of theta functions, jets along Schur matrix entries. Weil
representation of an orthogonal sum restricts to the tensor product on block elements.
```

**Imports**  [`Lib.GLn.SchurModule.RationalRep`](Lib.GLn.md#libglnschurmodulerationalrep), [`Lib.Weil.Construction.PairDefs`](Lib.Weil.md#libweilconstructionpairdefs)

**Used by**  [`Lib.Weil.Fock.EntireTheta`](Lib.Weil.md#libweilfockentiretheta), [`Lib.GLn.SchurModule.SchurOrthogonality`](Lib.GLn.md#libglnschurmoduleschurorthogonality)

## Lib.Weil.Fock.EntireTheta

[Source](../../GRH/src/Lib/Weil/Fock/EntireTheta.lean) · 38 lines in the indexed edition

```text
Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known
result; see Lib.Weil.Fock.OscillatorPair).

This file: Theta function of a real vacuum datum is entire and determines the datum.
```

**Imports**  [`Lib.Weil.Fock.RealData`](Lib.Weil.md#libweilfockrealdata), [`Lib.Weil.Construction.DataProduct`](Lib.Weil.md#libweilconstructiondataproduct)

**Used by**  [`Lib.Weil.Construction.FinitePart`](Lib.Weil.md#libweilconstructionfinitepart), [`Lib.General.Algebra.JetRename`](Lib.General.md#libgeneralalgebrajetrename)

## Lib.Weil.Construction.FinitePart

[Source](../../GRH/src/Lib/Weil/Construction/FinitePart.lean) · 67 lines in the indexed edition

```text
Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Finite part of the Weil representation: stable, smooth, vacuum characterised by lattice
invariance.
```

**Imports**  [`Lib.Weil.Fock.EntireTheta`](Lib.Weil.md#libweilfockentiretheta)

**Used by**  [`Lib.Weil.MixedModel.NameWeilAction`](Lib.Weil.md#libweilmixedmodelnameweilaction)

## Lib.Weil.MixedModel.NameWeilAction

[Source](../../GRH/src/Lib/Weil/MixedModel/NameWeilAction.lean) · 194 lines in the indexed edition

```text
Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Coordinate changes keeping the vacuum intertwine Heisenberg and Weil operators (negation,
conjugation). Schrödinger data are compatible with direct sums and changes of space. Weil action in
the Schrödinger model at split finite places; products over disjoint places.
```

**Imports**  [`Lib.Weil.MixedModel.Names`](Lib.Weil.md#libweilmixedmodelnames), [`Lib.Weil.Construction.FinitePart`](Lib.Weil.md#libweilconstructionfinitepart)

**Used by**  [`Lib.Weil.Construction.ConjugateJetDefs`](Lib.Weil.md#libweilconstructionconjugatejetdefs), [`Lib.Weil.MixedModel.ZeroTerm`](Lib.Weil.md#libweilmixedmodelzeroterm)

## Lib.Weil.Construction.ConjugateJetDefs

[Source](../../GRH/src/Lib/Weil/Construction/ConjugateJetDefs.lean) · 37 lines in the indexed edition

```text
Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

Part of: Galois action on CM theta functions and on the finite Weil representation (known result;
see Lib.CM.Reciprocity.SemilinearWeilLaw).

This file: Definition of tight frames in the unimodular lattice, with multiplicities. Definition:
orthogonality relation between translates of the vacuum and of a finite vector. Relation: jets of
one vector are Galois conjugates of those of another.
```

**Imports**  [`Lib.Weil.MixedModel.NameWeilAction`](Lib.Weil.md#libweilmixedmodelnameweilaction)

**Used by**  [`Lib.Weil.Construction.FockThetaFunctions`](Lib.Weil.md#libweilconstructionfockthetafunctions)

## Lib.Weil.Construction.FockThetaFunctions

[Source](../../GRH/src/Lib/Weil/Construction/FockThetaFunctions.lean) · 108 lines in the indexed edition

```text
Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Entire canonical theta functions come from finite Weil vectors, with Schur
orthogonality.
```

**Imports**  [`Lib.Shimura.GoodReduction.ThetaOrthogonality`](Lib.Shimura.md#libshimuragoodreductionthetaorthogonality), [`Lib.Shimura.Uniformisation.PeriodLattice`](Lib.Shimura.md#libshimurauniformisationperiodlattice), [`Lib.Weil.Construction.ConjugateJetDefs`](Lib.Weil.md#libweilconstructionconjugatejetdefs)

**Used by**  [`New.Curve.PeriodDefs`](New.Curve.md#newcurveperioddefs), [`Lib.Adelic.Hecke.ClassSumBounds`](Lib.Adelic.md#libadelicheckeclasssumbounds), [`Lib.ClassField.LocalDuality.CrystallineDuality`](Lib.ClassField.md#libclassfieldlocaldualitycrystallineduality)

## Lib.Weil.DualPair.Lift

[Source](../../GRH/src/Lib/Weil/DualPair/Lift.lean) · 116 lines in the indexed edition

```text
Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

This file: Moderate growth of theta kernels; lifts converge, are equivariant, adjoint to
descents.
```

**Imports**  [`Lib.Adelic.CuspForms.Petersson`](Lib.Adelic.md#libadeliccuspformspetersson)

**Used by**  [`Lib.Weil.DualPair.DescentsVanishDef`](Lib.Weil.md#libweildualpairdescentsvanishdef)

## Lib.Weil.MixedModel.NameModulus

[Source](../../GRH/src/Lib/Weil/MixedModel/NameModulus.lean) · 180 lines in the indexed edition

```text
Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

This file: Moduli prime to their conjugate; theta kernel of a polynomial and function modulo m.
Reduction of integral adeles modulo m, lifted functions, primitive additive character modulo m.
```

**Imports**  [`Lib.Weil.MixedModel.Names`](Lib.Weil.md#libweilmixedmodelnames), [`Lib.General.Algebra.LatticeComplement`](Lib.General.md#libgeneralalgebralatticecomplement)

**Used by**  [`Lib.Weil.DualPair.PairReal`](Lib.Weil.md#libweildualpairpairreal)

## Lib.Weil.Fock.OscillatorPair

[Source](../../GRH/src/Lib/Weil/Fock/OscillatorPair.lean) · 143 lines in the indexed edition

```text
Known result: the Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q). The
space here is the L¹ (Feichtinger) space of vacuum coefficients instead of the Hilbert Fock space.
No kernel formula is proved, only the derivative and coefficients between harmonic polynomials, with
weighted moments in place of Schwartz seminorms. Source: M. G. Davidson, The harmonic representation
of U(p,q) and its connection with the generalized unit disk, Pacific J. Math. 129 (1987), §1 and
Prop. 2.2; G. B. Folland, Harmonic Analysis in Phase Space (1989), ch. 1, 4; H. Reiter, Metaplectic
Groups and Segal Algebras, LNM 1382 (1989).

This file: Derivative of oscillator representation on polynomial vectors is the quadratic
creation-annihilation operator. Real unitary dual pair on Fock space: unitarity, derivative,
positivity on harmonics.
```

**Imports**  [`Lib.Weil.Fock.FockHarmonicCoeff`](Lib.Weil.md#libweilfockfockharmoniccoeff), [`Lib.Weil.DualPair.Kronecker`](Lib.Weil.md#libweildualpairkronecker), [`Lib.DiscreteSeries.Rigidity.AnalyticVectors`](Lib.DiscreteSeries.md#libdiscreteseriesrigidityanalyticvectors)

**Used by**  [`Lib.Weil.DualPair.PairSplitting`](Lib.Weil.md#libweildualpairpairsplitting), [`Lib.DiscreteSeries.Theta.LocalThetaCorrespondence`](Lib.DiscreteSeries.md#libdiscreteseriesthetalocalthetacorrespondence), [`New.Weil.FockCoeffDecay`](New.Weil.md#newweilfockcoeffdecay)

## Lib.Weil.MixedModel.HyperbolicSpace

[Source](../../GRH/src/Lib/Weil/MixedModel/HyperbolicSpace.lean) · 66 lines in the indexed edition

```text
Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: Framed hyperbolic space; matrices unitary at infinity and integral at finite places.
```

**Imports**  [`Lib.Weil.Construction.ThetaFunctional`](Lib.Weil.md#libweilconstructionthetafunctional)

**Used by**  [`Lib.Weil.MixedModel.ZeroTerm`](Lib.Weil.md#libweilmixedmodelzeroterm)

## Lib.Weil.MixedModel.ZeroTerm

[Source](../../GRH/src/Lib/Weil/MixedModel/ZeroTerm.lean) · 613 lines in the indexed edition

```text
Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: Splittings along isotropic subspaces, Levi and unipotent radical of the parabolic,
adapted points. Heisenberg law in split coordinates; real vacuum becomes the Gaussian of the mixed
model. Finite vacuum and Schwartz-Bruhat data in the mixed model: partial Fourier transform. Zero
term and mixed Schrödinger model; theta expansion; vacuum is Gaussian times lattice indicator.
```

**Imports**  [`Lib.Weil.MixedModel.HyperbolicSpace`](Lib.Weil.md#libweilmixedmodelhyperbolicspace), [`Lib.Weil.MixedModel.NameWeilAction`](Lib.Weil.md#libweilmixedmodelnameweilaction)

**Used by**  [`Lib.Weil.MixedModel.MixedModelIntegrable`](Lib.Weil.md#libweilmixedmodelmixedmodelintegrable)

## Lib.Weil.MixedModel.MixedModelIntegrable

[Source](../../GRH/src/Lib/Weil/MixedModel/MixedModelIntegrable.lean) · 22 lines in the indexed edition

```text
Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: The mixed Schrödinger model function of a vector is continuous and integrable.
```

**Imports**  [`Lib.Weil.MixedModel.ZeroTerm`](Lib.Weil.md#libweilmixedmodelzeroterm)

**Used by**  [`Lib.Weil.MixedModel.ZeroTermLaw`](Lib.Weil.md#libweilmixedmodelzerotermlaw)

## Lib.Weil.MixedModel.ZeroTermLaw

[Source](../../GRH/src/Lib/Weil/MixedModel/ZeroTermLaw.lean) · 98 lines in the indexed edition

```text
Known result: the Schrödinger and mixed models of the Weil representation and the action of
parabolic subgroups. This file treats adelic unitary groups over a CM field and uses vectors with
integrable coefficients instead of Schwartz functions. The representation is normalised by its
vacuum coefficient, so the parabolic and split-place formulas are proved rather than taken as the
definition. Source: C. Mœglin, M.-F. Vignéras, J.-L. Waldspurger, Correspondances de Howe sur un
corps p-adique, LNM 1291, 1987; S. Kudla, Splitting metaplectic covers of dual reductive pairs,
Israel J. Math. 87 (1994) 361–401; A. Weil, Acta Math. 111 (1964) n° 16–19, 41.

This file: Parabolic subgroup acts on the zero term by an explicit character of the determinant.
```

**Imports**  [`Lib.Weil.MixedModel.MixedModelIntegrable`](Lib.Weil.md#libweilmixedmodelmixedmodelintegrable)

**Used by**  [`Lib.Weil.MixedModel.HyperbolicSplitting`](Lib.Weil.md#libweilmixedmodelhyperbolicsplitting)

## Lib.Weil.MixedModel.HyperbolicSplitting

[Source](../../GRH/src/Lib/Weil/MixedModel/HyperbolicSplitting.lean) · 9 lines in the indexed edition

```text
Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: Standard polarisation of the hyperbolic space as a splitting.
```

**Imports**  [`Lib.Weil.MixedModel.ZeroTermLaw`](Lib.Weil.md#libweilmixedmodelzerotermlaw)

**Used by**  [`Lib.Weil.MixedModel.AdaptedSplitting`](Lib.Weil.md#libweilmixedmodeladaptedsplitting)

## Lib.Weil.MixedModel.AdaptedSplitting

[Source](../../GRH/src/Lib/Weil/MixedModel/AdaptedSplitting.lean) · 90 lines in the indexed edition

```text
Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

Part of: Witt's extension theorem for hermitian forms; unimodular lattices; Iwasawa decomposition
(known result; see Lib.SiegelWeil.SingularForms.AdaptedHom).

This file: Zero term along an isotropic subspace taken in stages; independent of the frame. Witt
decomposition: every isotropic frame splits off hyperbolic planes plus a framed complement. Adapted
splittings; the standard splitting of a space plus hyperbolic planes.
```

**Imports**  [`Lib.Adelic.Landherr.Landherr`](Lib.Adelic.md#libadeliclandherrlandherr), [`Lib.Weil.MixedModel.HyperbolicSplitting`](Lib.Weil.md#libweilmixedmodelhyperbolicsplitting)

**Used by**  [`Lib.Weil.DualPair.PairSplitting`](Lib.Weil.md#libweildualpairpairsplitting), [`Lib.Adelic.CuspForms.CuspStep`](Lib.Adelic.md#libadeliccuspformscuspstep)

## Lib.Weil.DualPair.PairSplitting

[Source](../../GRH/src/Lib/Weil/DualPair/PairSplitting.lean) · 322 lines in the indexed edition

```text
Known result: Adelic Weil representation of a unitary group and the invariant theta functional.
The form here treats CM fields with enough roots of unity, a splitting character and a self-dual
rank-one lattice, and it uses no polarisation. Vectors are integrable coefficients against a vacuum,
the vacuum coefficient fixes the splitting, and the sign of the finite cocycle comes from a
congruence modulo 4. Source: A. Weil, Sur certains groupes d'opérateurs unitaires, Acta Math. 111
(1964), n° 16-19 Thm 4, n° 41 Thm 6; S. Kudla, Splitting metaplectic covers of dual reductive pairs,
Israel J. Math. 87 (1994) 361-401; H. Reiter, Metaplectic Groups and Segal Algebras, LNM 1382 (1989)
(space of data, after H. Feichtinger, On a new Segal algebra, Monatsh. Math. 92 (1981)); E. Zelenov,
p-adic Heisenberg group and Maslov index, Comm. Math. Phys. 155 (1993) 489-502, Prop. 4 (cocycle of
three lattices); Robinson and Rawnsley, Mem. AMS 410 (1989) (real normalisation).

Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

This file: Rational points of the unitary group fix the theta functional, by doubling. Kronecker
coordinates of rational maps on the Hom space; invertible Gram matrix. Dual pair acting on Hom(S,T):
determinants, continuity, unitarity, automorphy of theta kernels. Mixed model for a dual pair: Levi
and unipotent action, theta expansion.
```

**Imports**  [`Lib.Adelic.Landherr.WeakApprox`](Lib.Adelic.md#libadeliclandherrweakapprox), [`Lib.Weil.Fock.OscillatorPair`](Lib.Weil.md#libweilfockoscillatorpair), [`Lib.Weil.MixedModel.AdaptedSplitting`](Lib.Weil.md#libweilmixedmodeladaptedsplitting)

**Used by**  [`Lib.Weil.DualPair.PairReal`](Lib.Weil.md#libweildualpairpairreal), [`Lib.SiegelWeil.SingularForms.AdaptedHom`](Lib.SiegelWeil.md#libsiegelweilsingularformsadaptedhom), [`Lib.Weil.DualPair.PairSumNegation`](Lib.Weil.md#libweildualpairpairsumnegation), [`New.Seesaw.IntegralAway`](New.Seesaw.md#newseesawintegralaway)

## Lib.Weil.DualPair.PairReal

[Source](../../GRH/src/Lib/Weil/DualPair/PairReal.lean) · 105 lines in the indexed edition

```text
Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known result;
see Lib.Weil.Fock.OscillatorPair).

This file: Real dual pair on Fock space; maximal compact subgroups act by substitution and
character.
```

**Imports**  [`Lib.Weil.MixedModel.NameModulus`](Lib.Weil.md#libweilmixedmodelnamemodulus), [`Lib.Adelic.CuspForms.Petersson`](Lib.Adelic.md#libadeliccuspformspetersson), [`Lib.Weil.DualPair.PairSplitting`](Lib.Weil.md#libweildualpairpairsplitting)

**Used by**  [`Lib.Weil.DualPair.DescentsVanishDef`](Lib.Weil.md#libweildualpairdescentsvanishdef), [`Lib.Weil.DualPair.DatumLevel`](Lib.Weil.md#libweildualpairdatumlevel), [`Lib.ClassField.HeckeCharacter.CharOfDet`](Lib.ClassField.md#libclassfieldheckecharactercharofdet)

## Lib.Weil.DualPair.DescentsVanishDef

[Source](../../GRH/src/Lib/Weil/DualPair/DescentsVanishDef.lean) · 10 lines in the indexed edition

```text
A step of the proof of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth,
rapid decay.

This file: Predicate: all theta descents with data vacuum at given places vanish.
```

**Imports**  [`Lib.Weil.DualPair.Lift`](Lib.Weil.md#libweildualpairlift), [`Lib.Weil.DualPair.PairReal`](Lib.Weil.md#libweildualpairpairreal)

**Used by**  [`Lib.Weil.DualPair.KernelDecay`](Lib.Weil.md#libweildualpairkerneldecay)

## Lib.Weil.DualPair.KernelDecay

[Source](../../GRH/src/Lib/Weil/DualPair/KernelDecay.lean) · 141 lines in the indexed edition

```text
Known result: Functoriality, seesaw, growth and rapid decay for theta kernels of unitary dual
pairs. Here both spaces are hermitian and act on the maps between them. Decay is proved for data
supported on maps of full rank at split places, by small shifts along a short isotropic vector
instead of Siegel sets. Source: S. Kudla, Seesaw dual reductive pairs, Progr. Math. 46 (1984);
Harris, Kudla, Sweet, Theta dichotomy for unitary groups, J. Amer. Math. Soc. 9 (1996), section 1
(local splittings and their seesaw compatibility); decay: Kudla, Rallis, A regularized Siegel-Weil
formula: the first term identity, Ann. Math. 140 (1994).

This file: Rapid decay of theta kernels for data supported on full-rank maps at split places.
```

**Imports**  [`Lib.Weil.DualPair.DescentsVanishDef`](Lib.Weil.md#libweildualpairdescentsvanishdef)

**Used by**  [`Lib.Weil.DualPair.ModularDataDecay`](Lib.Weil.md#libweildualpairmodulardatadecay), [`Lib.Weil.DualPair.FourierCoefficient`](Lib.Weil.md#libweildualpairfouriercoefficient)

## Lib.Weil.DualPair.ModularDataDecay

[Source](../../GRH/src/Lib/Weil/DualPair/ModularDataDecay.lean) · 63 lines in the indexed edition

```text
Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

This file: Operator norm of block diagonal matrices; block embeddings are proper maps. Rapid decay
of theta kernels for data mod m supported on full-rank matrices.
```

**Imports**  [`Lib.Weil.DualPair.KernelDecay`](Lib.Weil.md#libweildualpairkerneldecay)

**Used by**  [`New.DiscreteSeries.RestrictionLemma`](New.DiscreteSeries.md#newdiscreteseriesrestrictionlemma), [`Lib.ClassField.HeckeCharacter.LevelModulus`](Lib.ClassField.md#libclassfieldheckecharacterlevelmodulus)

## Lib.Weil.Periods.DegreeAndUnipotent

[Source](../../GRH/src/Lib/Weil/Periods/DegreeAndUnipotent.lean) · 130 lines in the indexed edition

```text
Part of: Transfer of Bessel and Fourier–Jacobi periods under a theta lift (one unfolding step)
(known result; see Lib.Weil.Periods.UnfoldingStep).

This file: Graded hermitian spaces: definite part plus string, unipotent and Bessel subgroups.
Degree of graded matrices, adjoints, basic facts on the Bessel subgroup.
```

**Imports**  [`Lib.Adelic.Unitary.SpaceBasic`](Lib.Adelic.md#libadelicunitaryspacebasic)

**Used by**  [`New.Seesaw.LatticeAndTorsionDefs`](New.Seesaw.md#newseesawlatticeandtorsiondefs), [`Lib.Weil.Periods.FiniteBesselGroup`](Lib.Weil.md#libweilperiodsfinitebesselgroup)

## Lib.Weil.DualPair.FourierCoefficient

[Source](../../GRH/src/Lib/Weil/DualPair/FourierCoefficient.lean) · 164 lines in the indexed edition

```text
Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

Part of: Fourier coefficients of theta lifts as periods over stabilisers (known result; see
Lib.Shimura.ComplexTheta.PeriodVanishing).

This file: Real mixed model of an adapted splitting; slices factor into real and finite parts.
Mixed-model terms of a theta kernel: equivariance, moderate growth, integrability for onto data.
Fourier coefficient of a theta lift as sum over frames, unfolded by Witt.
```

**Imports**  [`Lib.SiegelWeil.SingularForms.AdaptedHom`](Lib.SiegelWeil.md#libsiegelweilsingularformsadaptedhom), [`Lib.Weil.DualPair.KernelDecay`](Lib.Weil.md#libweildualpairkerneldecay)

**Used by**  [`Lib.Weil.Lift.Edge`](Lib.Weil.md#libweilliftedge), [`Lib.Weil.DualPair.ThetaIntegralLaws`](Lib.Weil.md#libweildualpairthetaintegrallaws), [`Lib.Shimura.ComplexTheta.PeriodVanishing`](Lib.Shimura.md#libshimuracomplexthetaperiodvanishing)

## Lib.Weil.Lift.Edge

[Source](../../GRH/src/Lib/Weil/Lift/Edge.lean) · 124 lines in the indexed edition

```text
Known result: Joint harmonics and global theta lifts between discrete series types. Here the
parameter has large gaps, and the types are given by integrable projector kernels. The lift is shown
to carry forms fixed by one kernel to forms fixed by the other, in both directions, without Howe
duality. Source: J.-S. Li, Theta lifting for unitary representations with nonzero cohomology, Duke
Math. J. 61 (1990); Howe, JAMS 2 (1989); A. Ichino, arXiv 2002.09148, Lemma 7.8.

This file: Theta lifts with joint harmonic data carry discrete series forms to the corresponding
type.
```

**Imports**  [`Lib.DiscreteSeries.Theta.JointHarmonicExists`](Lib.DiscreteSeries.md#libdiscreteseriesthetajointharmonicexists), [`Lib.DiscreteSeries.Theta.LocalThetaCorrespondence`](Lib.DiscreteSeries.md#libdiscreteseriesthetalocalthetacorrespondence), [`Lib.Weil.DualPair.FourierCoefficient`](Lib.Weil.md#libweildualpairfouriercoefficient), [`Lib.Adelic.CuspForms.ReproducingKernel`](Lib.Adelic.md#libadeliccuspformsreproducingkernel)

**Used by**  [`New.Exchange.GridParameters`](New.Exchange.md#newexchangegridparameters), [`Lib.Weil.Lift.Staircase`](Lib.Weil.md#libweilliftstaircase), [`Lib.Weil.Lift.Arrow`](Lib.Weil.md#libweilliftarrow)

## Lib.Weil.Unramified.UniformiserScalar

[Source](../../GRH/src/Lib/Weil/Unramified/UniformiserScalar.lean) · 8 lines in the indexed edition

```text
Part of: Commutativity of the spherical Hecke algebra of GL_n; Eichler commutation relation
(known result; see Lib.General.LinearAlgebra.ColumnLattices).

This file: Scalar by which a uniformiser acts in the Weil representation.
```

**Imports**  [`Lib.ClassField.HeckeL.AutCharLFunction`](Lib.ClassField.md#libclassfieldheckelautcharlfunction)

**Used by**  [`Lib.Adelic.CuspForms.LevelForms`](Lib.Adelic.md#libadeliccuspformslevelforms), [`Lib.Weil.Unramified.HeckeTransfer`](Lib.Weil.md#libweilunramifiedhecketransfer)

## Lib.Weil.DualPair.DatumLevel

[Source](../../GRH/src/Lib/Weil/DualPair/DatumLevel.lean) · 16 lines in the indexed edition

```text
Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

This file: Finite vectors of the Weil representation are fixed by open subgroups.
```

**Imports**  [`Lib.General.LinearAlgebra.BlockMatrices`](Lib.General.md#libgenerallinearalgebrablockmatrices), [`Lib.Weil.DualPair.PairReal`](Lib.Weil.md#libweildualpairpairreal)

**Used by**  [`Lib.Weil.CompactLift.BranchingPeriod`](Lib.Weil.md#libweilcompactliftbranchingperiod), [`Lib.Weil.Lift.Arrow`](Lib.Weil.md#libweilliftarrow)

## Lib.Weil.CompactLift.BranchingPeriod

[Source](../../GRH/src/Lib/Weil/CompactLift/BranchingPeriod.lean) · 165 lines in the indexed edition

```text
Part of: Theta lift for a definite unitary pair as a class sum on algebraic modular forms (known
result; see Lib.Weil.CompactLift.RallisFormula).

Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms (known
result; see Lib.Adelic.CuspForms.Petersson).

This file: Matrix of jets is an equivariant kernel for definite unitary theta lifts. Restriction
period of algebraic forms as class sum through the unique branching map.
```

**Imports**  [`Lib.General.Algebra.JetRename`](Lib.General.md#libgeneralalgebrajetrename), [`Lib.Adelic.CuspForms.AlgebraicForms`](Lib.Adelic.md#libadeliccuspformsalgebraicforms), [`Lib.Weil.DualPair.DatumLevel`](Lib.Weil.md#libweildualpairdatumlevel)

**Used by**  [`Lib.ClassField.HeckeCharacter.LevelModulus`](Lib.ClassField.md#libclassfieldheckecharacterlevelmodulus), [`Lib.Weil.Periods.BesselIntegral`](Lib.Weil.md#libweilperiodsbesselintegral)

## Lib.Weil.GaussSum.ShearInvariance

[Source](../../GRH/src/Lib/Weil/GaussSum/ShearInvariance.lean) · 161 lines in the indexed edition

```text
Known result: Gauss sums of a character of the determinant over matrix rings. Only
one-dimensional ramified characters are treated, and the exact value is not computed. Only the
eigen-relation, the vanishing at singular index and the modulus are obtained, for matrices over a
finite ring and for scalars over the integers of a product of local fields. Source: T. Kondo, On
Gaussian sums attached to the general linear groups over finite fields, J. Math. Soc. Japan 15
(1963) 244–255; for the scalar case over finite rings, E. Lamprecht, Math. Nachr. 9 (1953), see K.
Conrad, Gauss and Jacobi sums on finite fields and Z/mZ, §4; for the local scalar case, Tate's
thesis §2.5.

This file: Cut-off ramified character: periodic, of norm one on units, locally constant. The cut-off
inverse character is multiplicative on integers. Standard ramified data given by determinants; they
are partners and Schwartz-Bruhat. Local Gauss sum from the residue ring; three-block integral frames
and standard data. Invariance under block translations implies invariance under shears of standard
data.
```

**Imports**  [`Lib.General.LinearAlgebra.PartnerAlgebra`](Lib.General.md#libgenerallinearalgebrapartneralgebra)

**Used by**  [`Lib.ClassField.HeckeCharacter.LineParabolic`](Lib.ClassField.md#libclassfieldheckecharacterlineparabolic), [`New.Exchange.BlockPartners`](New.Exchange.md#newexchangeblockpartners)

## Lib.Weil.DualPair.PairSumNegation

[Source](../../GRH/src/Lib/Weil/DualPair/PairSumNegation.lean) · 243 lines in the indexed edition

```text
Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Finite-place action of a dual pair on data; explicit scalars at split places. Theta
functional is canonical, transported by isometries, multiplicative on orthogonal sums. Theta kernels
under orthogonal sums (seesaw factorisation) and negation of the form.
```

**Imports**  [`Lib.Weil.DualPair.PairSplitting`](Lib.Weil.md#libweildualpairpairsplitting)

**Used by**  [`Lib.Weil.DualPair.TwoLineTerms`](Lib.Weil.md#libweildualpairtwolineterms), [`Lib.Weil.Unramified.HeckeTransfer`](Lib.Weil.md#libweilunramifiedhecketransfer), [`Lib.SiegelWeil.SingularForms.SingularForms`](Lib.SiegelWeil.md#libsiegelweilsingularformssingularforms), [`Lib.Weil.DualPair.Flip`](Lib.Weil.md#libweildualpairflip), [`Lib.GaloisRep.Main.AttachedDeterminant`](Lib.GaloisRep.md#libgaloisrepmainattacheddeterminant)

## Lib.Weil.DualPair.TwoLineTerms

[Source](../../GRH/src/Lib/Weil/DualPair/TwoLineTerms.lean) · 220 lines in the indexed edition

```text
Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

Part of: Tower property: constant term of a theta lift along an isotropic line (known result; see
Lib.SiegelWeil.Tower.LargeSideConstantTerm).

This file: Rules for theta kernels with data mod m: twists, level action, sums, conjugation. Two
mixed models along isotropic lines: Levi action and Poisson equality of sums.
```

**Imports**  [`Lib.ClassField.HeckeCharacter.LocalCharacters`](Lib.ClassField.md#libclassfieldheckecharacterlocalcharacters), [`Lib.Weil.DualPair.PairSumNegation`](Lib.Weil.md#libweildualpairpairsumnegation)

**Used by**  [`Lib.Weil.DualPair.ThetaIntegralLaws`](Lib.Weil.md#libweildualpairthetaintegrallaws)

## Lib.Weil.DualPair.ThetaIntegralLaws

[Source](../../GRH/src/Lib/Weil/DualPair/ThetaIntegralLaws.lean) · 76 lines in the indexed edition

```text
Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: Name for the real slice of a datum in the mixed model. Real part of the slice at an
isotropic line in the constant term. Basic laws of theta integrals: equivariance, linearity,
automorphy, boundedness for full-rank data.
```

**Imports**  [`Lib.Weil.DualPair.TwoLineTerms`](Lib.Weil.md#libweildualpairtwolineterms), [`Lib.Weil.DualPair.FourierCoefficient`](Lib.Weil.md#libweildualpairfouriercoefficient)

**Used by**  [`Lib.ClassField.HeckeCharacter.LevelModulus`](Lib.ClassField.md#libclassfieldheckecharacterlevelmodulus), [`Lib.SiegelWeil.Formula.ZeroTermHeight`](Lib.SiegelWeil.md#libsiegelweilformulazerotermheight), [`Lib.Weil.MixedModel.EquivariantCoefficients`](Lib.Weil.md#libweilmixedmodelequivariantcoefficients), [`Lib.SiegelWeil.Tower.ConstantTerm`](Lib.SiegelWeil.md#libsiegelweiltowerconstantterm), [`New.Exchange.ExchangeDifference`](New.Exchange.md#newexchangeexchangedifference)

## Lib.Weil.Lift.Staircase

[Source](../../GRH/src/Lib/Weil/Lift/Staircase.lean) · 204 lines in the indexed edition

```text
Known result: harmonic highest vectors for (U(p,q), U(n)) give holomorphic vectors. Only one
direction is proved, namely that harmonic highest vectors, such as products of leading minors, have
matrix coefficients that extend holomorphically with an explicit weight. No decomposition theorem is
proved. Source: M. Kashiwara, M. Vergne, On the Segal–Shale–Weil representations and harmonic
polynomials, Invent. Math. 44 (1978) 1–48, III 6.3, 7.2; Davidson 1987, Prop. 2.2, Thm 2.9.

Part of: Joint harmonics and global theta lifts between discrete series types (known result; see
Lib.Weil.Lift.Edge).

This file: Holomorphic Fock vectors and kernels; automorphic functions of a level, basic API.
Dictionary between residue-matrix functions, moduli and named Weil data; finite Fourier expansion. A
rapidly decreasing function of a level times a theta kernel keeps both properties. Products of
minors are joint harmonic highest vectors for (U(p,q), U(n)), Kashiwara–Vergne.
```

**Imports**  [`Lib.Weil.Lift.Edge`](Lib.Weil.md#libweilliftedge), [`Lib.ClassField.HeckeCharacter.LevelModulus`](Lib.ClassField.md#libclassfieldheckecharacterlevelmodulus)

**Used by**  [`New.Seesaw.NamesAtSplitLevel`](New.Seesaw.md#newseesawnamesatsplitlevel), [`Lib.SiegelWeil.RallisInner.SharpData`](Lib.SiegelWeil.md#libsiegelweilrallisinnersharpdata), [`New.Forms.AuxiliaryPair`](New.Forms.md#newformsauxiliarypair), [`Lib.CM.Reciprocity.SemilinearWeilLaw`](Lib.CM.md#libcmreciprocitysemilinearweillaw), [`Lib.DiscreteSeries.Holomorphic.NearMaximum`](Lib.DiscreteSeries.md#libdiscreteseriesholomorphicnearmaximum)

## Lib.Weil.Lift.Arrow

[Source](../../GRH/src/Lib/Weil/Lift/Arrow.lean) · 86 lines in the indexed edition

```text
Part of: Joint harmonics and global theta lifts between discrete series types (known result; see
Lib.Weil.Lift.Edge).

This file: Theta lift on forms: equivariance, adjoint, matched real data lift types to types.
```

**Imports**  [`Lib.Weil.DualPair.DatumLevel`](Lib.Weil.md#libweildualpairdatumlevel), [`Lib.Weil.Lift.Edge`](Lib.Weil.md#libweilliftedge)

**Used by**  [`Lib.Weil.Unramified.HeckeTransfer`](Lib.Weil.md#libweilunramifiedhecketransfer)

## Lib.Weil.Unramified.HeckeTransfer

[Source](../../GRH/src/Lib/Weil/Unramified/HeckeTransfer.lean) · 116 lines in the indexed edition

```text
Part of: Commutativity of the spherical Hecke algebra of GL_n; Eichler commutation relation
(known result; see Lib.General.LinearAlgebra.ColumnLattices).

This file: Eichler commutation relation of Hecke polynomials through theta lifts at split places.
```

**Imports**  [`Lib.Weil.Unramified.UniformiserScalar`](Lib.Weil.md#libweilunramifieduniformiserscalar), [`Lib.Weil.DualPair.PairSumNegation`](Lib.Weil.md#libweildualpairpairsumnegation), [`Lib.Weil.Lift.Arrow`](Lib.Weil.md#libweilliftarrow)

**Used by**  [`Lib.SiegelWeil.Formula.SiegelSets`](Lib.SiegelWeil.md#libsiegelweilformulasiegelsets)

## Lib.Weil.MixedModel.EquivariantCoefficients

[Source](../../GRH/src/Lib/Weil/MixedModel/EquivariantCoefficients.lean) · 197 lines in the indexed edition

```text
Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

Part of: Tower property: constant term of a theta lift along an isotropic line (known result; see
Lib.SiegelWeil.Tower.LargeSideConstantTerm).

Part of: Singular forms are governed by their coefficients at unimodular indices (known result; see
Lib.SiegelWeil.SingularForms.SingularForms).

This file: Archimedean Tate integral of slices of a rapid datum converges and is rapid. Mixed-model
slice of a Schwartz-Bruhat datum as partial Fourier transform at places S. Finite slices of standard
framed data along an isotropic subspace. Unit law of a tame character;
idele of inverse uniformisers and its modulus. Fourier coefficient as functional of local datum,
laws under shears and centre.
```

**Imports**  [`Lib.SiegelWeil.StrongApproximation.EqualRankConstant`](Lib.SiegelWeil.md#libsiegelweilstrongapproximationequalrankconstant), [`Lib.Weil.DualPair.ThetaIntegralLaws`](Lib.Weil.md#libweildualpairthetaintegrallaws)

**Used by**  [`Lib.SiegelWeil.Formula.SiegelWeilFormula`](Lib.SiegelWeil.md#libsiegelweilformulasiegelweilformula), [`New.Exchange.DeterminantVectors`](New.Exchange.md#newexchangedeterminantvectors), [`Lib.SiegelWeil.Tower.LineGaussSum`](Lib.SiegelWeil.md#libsiegelweiltowerlinegausssum), [`New.Exchange.StandardCoefficients`](New.Exchange.md#newexchangestandardcoefficients), [`New.Exchange.NonnegativeVanishing`](New.Exchange.md#newexchangenonnegativevanishing)

## Lib.Weil.Periods.FiniteBesselGroup

[Source](../../GRH/src/Lib/Weil/Periods/FiniteBesselGroup.lean) · 167 lines in the indexed edition

```text
Part of: Transfer of Bessel and Fourier–Jacobi periods under a theta lift (one unfolding step)
(known result; see Lib.Weil.Periods.UnfoldingStep).

This file: Base point of the surviving orbit, shift character, generic Bessel/Fourier-Jacobi
functions. Graded hermitian matrices, adjoints; Bessel subgroup is unipotent radical times definite
unitary group. Rational coordinates of finite adelic points; finite parts of the Bessel subgroup.
```

**Imports**  [`Lib.General.NumberTheory.UpsilonValues`](Lib.General.md#libgeneralnumbertheoryupsilonvalues), [`Lib.Weil.Periods.DegreeAndUnipotent`](Lib.Weil.md#libweilperiodsdegreeandunipotent)

**Used by**  [`Lib.Weil.Periods.DegreeOfT`](Lib.Weil.md#libweilperiodsdegreeoft), [`Lib.LocalGL.TraceFormula.TraceComparison`](Lib.LocalGL.md#liblocalgltraceformulatracecomparison)

## Lib.Weil.Periods.DegreeOfT

[Source](../../GRH/src/Lib/Weil/Periods/DegreeOfT.lean) · 39 lines in the indexed edition

```text
Part of: Transfer of Bessel and Fourier–Jacobi periods under a theta lift (one unfolding step)
(known result; see Lib.Weil.Periods.UnfoldingStep).

This file: Minus the additive valuation, −ord_w, of a finite idele. The base point T: degree,
invariance modulo degree zero, T*T equals the shift.
```

**Imports**  [`Lib.Weil.Periods.FiniteBesselGroup`](Lib.Weil.md#libweilperiodsfinitebesselgroup)

**Used by**  [`Lib.General.Groups.IndexOfProduct`](Lib.General.md#libgeneralgroupsindexofproduct), [`Lib.Weil.Periods.BesselIntegral`](Lib.Weil.md#libweilperiodsbesselintegral), [`New.Seesaw.EqualLinesOrbit`](New.Seesaw.md#newseesawequallinesorbit)

## Lib.Weil.DualPair.Flip

[Source](../../GRH/src/Lib/Weil/DualPair/Flip.lean) · 86 lines in the indexed edition

```text
Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

This file: Adjoint map exchanges the two groups of a dual pair, up to a phase.
```

**Imports**  [`Lib.Weil.DualPair.PairSumNegation`](Lib.Weil.md#libweildualpairpairsumnegation)

**Used by**  [`Lib.SiegelWeil.RallisInner.SharpData`](Lib.SiegelWeil.md#libsiegelweilrallisinnersharpdata), [`New.Exchange.EqualRankValue`](New.Exchange.md#newexchangeequalrankvalue), [`Lib.Weil.DualPair.TwoEdgesOnePair`](Lib.Weil.md#libweildualpairtwoedgesonepair)

## Lib.Weil.MixedModel.RapidSections

[Source](../../GRH/src/Lib/Weil/MixedModel/RapidSections.lean) · 71 lines in the indexed edition

```text
Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: for ξ rapid, τ smooth of compact support and u smooth with unitary values, the vectors
τ(x)ω₀(u(x))ξ are the slices of one rapid vector.
```

**Imports**  [`Lib.General.LinearAlgebra.SmoothMatrices`](Lib.General.md#libgenerallinearalgebrasmoothmatrices), [`Lib.Weil.Fock.MixedFockModel`](Lib.Weil.md#libweilfockmixedfockmodel)

**Used by**  [`New.Exchange.RealPair`](New.Exchange.md#newexchangerealpair)

## Lib.Weil.Periods.BesselIntegral

[Source](../../GRH/src/Lib/Weil/Periods/BesselIntegral.lean) · 137 lines in the indexed edition

```text
Part of: Transfer of Bessel and Fourier–Jacobi periods under a theta lift (one unfolding step)
(known result; see Lib.Weil.Periods.UnfoldingStep).

Part of: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski theorems
(known result; see Lib.Adelic.Reduction.Defs).

This file: Heisenberg cocycle and translations on Hom in rational coordinates; kernels and
theta-lift predicate. Eichler maps; integral over the Bessel quotient reduced to the definite
unitary quotient.
```

**Imports**  [`Lib.Weil.Periods.DegreeOfT`](Lib.Weil.md#libweilperiodsdegreeoft), [`Lib.Weil.CompactLift.BranchingPeriod`](Lib.Weil.md#libweilcompactliftbranchingperiod)

**Used by**  [`Lib.Weil.CompactLift.RallisFormula`](Lib.Weil.md#libweilcompactliftrallisformula), [`Lib.Weil.DualPair.TwoEdgesOnePair`](Lib.Weil.md#libweildualpairtwoedgesonepair)

## Lib.Weil.CompactLift.RallisFormula

[Source](../../GRH/src/Lib/Weil/CompactLift/RallisFormula.lean) · 245 lines in the indexed edition

```text
Known result: Theta lift for a definite unitary pair as a class sum on algebraic modular forms.
The pair here is U(n)×U(n′) over a CM field with n < n′. The kernel is the matrix of Taylor
coefficients of the theta function against Schur polynomials, and the constant is left unspecified.
Source: B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999); Kashiwara–Vergne 1978; R.
Howe, Transcending classical invariant theory, JAMS 2 (1989).

Known result: Seesaw identity for periods of theta lifts. The form here is for any two unitary pairs
whose kernels agree up to moderate factors for a spanning set of Fock polynomials. If finite sums of
periods of the lift are proportional to a fixed family of numbers at all real translates, so are
those of the descent. Source: S. Kudla, Seesaw dual reductive pairs, in Automorphic forms of several
variables (Katata 1983), Progr. Math. 46, Birkhäuser 1984, 244–268.

Known result: Non-vanishing of theta lifts in large rank. The form here is for unitary groups with
target rank more than twice the source rank and for finite data sharp at a level, and it uses no
L-functions. If the lift vanishes, the real matrix coefficient of the datum convolves the form to
zero. Source: S. Rallis, Injectivity properties of liftings associated to Weil representations,
Compositio 52 (1984); J.-S. Li, Non-vanishing theorems for the cohomology of certain arithmetic
quotients, Crelle 428 (1992).

This file: Definite theta lift equals class-sum lift of algebraic forms; matching of parameters.
Seesaw: periods of a descent are read on periods of a lift. Rallis inner product formula for sharp
data; injectivity of the lift in Weil's range.
```

**Imports**  [`Lib.Shimura.IntegralModel.NeatLevel`](Lib.Shimura.md#libshimuraintegralmodelneatlevel), [`Lib.LocalGL.Green.LabelIdempotents`](Lib.LocalGL.md#liblocalglgreenlabelidempotents), [`Lib.CM.FormalGroup.FormalHeight`](Lib.CM.md#libcmformalgroupformalheight), [`Lib.Weil.Periods.BesselIntegral`](Lib.Weil.md#libweilperiodsbesselintegral), [`Lib.SiegelWeil.RallisInner.SharpData`](Lib.SiegelWeil.md#libsiegelweilrallisinnersharpdata), [`Lib.SiegelWeil.Mass.MassRatio`](Lib.SiegelWeil.md#libsiegelweilmassmassratio)

**Used by**  [`New.Exchange.CharacterLiftNorm`](New.Exchange.md#newexchangecharacterliftnorm), [`Lib.GLn.Dual.DualWeights`](Lib.GLn.md#libglndualdualweights), [`Lib.GaloisRep.EvenRank.ThetaLift`](Lib.GaloisRep.md#libgaloisrepevenrankthetalift)

## Lib.Weil.DualPair.TwoEdgesOnePair

[Source](../../GRH/src/Lib/Weil/DualPair/TwoEdgesOnePair.lean) · 150 lines in the indexed edition

```text
Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: Heisenberg group law and its normalisation by the dual pair, in rational coordinates.
Parabolic elements act on the zero term along an isotropic subspace; determinant bookkeeping. Tensor
of two Weil representations as one pair via adjoint; theta kernels multiply.
```

**Imports**  [`Lib.Weil.DualPair.Flip`](Lib.Weil.md#libweildualpairflip), [`Lib.Weil.Periods.BesselIntegral`](Lib.Weil.md#libweilperiodsbesselintegral)

**Used by**  [`New.Seesaw.EdgePair`](New.Seesaw.md#newseesawedgepair), [`Lib.Weil.Periods.UnfoldingStep`](Lib.Weil.md#libweilperiodsunfoldingstep)

## Lib.Weil.Periods.UnfoldingStep

[Source](../../GRH/src/Lib/Weil/Periods/UnfoldingStep.lean) · 379 lines in the indexed edition

```text
Known result: the transfer of Bessel and Fourier–Jacobi periods under a theta lift (one
unfolding step). This file treats unitary pairs and hook orbits with a definite complement, with the
Bessel and Fourier–Jacobi cases together. The period is taken against any continuous automorphic
function with the generic unipotent character, for a rapidly decreasing form, with absolute
convergence. Source: B. Wang Peng Jun, Global theta lifting and automorphic periods associated to
nilpotent orbits, J. Number Theory 271 (2025) 122–149, Prop. 3.2 and Thm. 4.5; for the local case,
R. Gomez, C.-B. Zhu, GAFA 24 (2014) 796–853; for unitary hooks, M. Furusawa, K. Morimoto, Math. Ann.
391 (2025) §3.

This file: Surviving rational orbit by Witt's theorem, its stabiliser, twists killing other terms.
Constant terms along graded isotropic subspaces: substitution rules, Fourier expansion, next generic
function. One unfolding step transferring Bessel or Fourier-Jacobi periods across a theta lift.
```

**Imports**  [`Lib.Weil.DualPair.TwoEdgesOnePair`](Lib.Weil.md#libweildualpairtwoedgesonepair)

**Used by**  [`New.Seesaw.IntegralAsCosetSum`](New.Seesaw.md#newseesawintegralascosetsum), [`New.Seesaw.LinesStep`](New.Seesaw.md#newseesawlinesstep)

## Lib.Weil.Fock.ReproducingFormula

[Source](../../GRH/src/Lib/Weil/Fock/ReproducingFormula.lean) · 116 lines in the indexed edition

```text
Known result: the basis problem in the stable range, as a reproducing formula. In this unitary
version at a fixed level, pairing with a holomorphic discrete series coefficient is a fixed finite
combination of values of theta lifts to a large definite group. This is deduced from injectivity by
linear duality. Source: S. Böcherer, Über die Fourier-Jacobi-Entwicklung Siegelscher
Eisensteinreihen, Math. Z. 183 (1983); J.-S. Li, Crelle 428 (1992).

Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known result;
see Lib.Weil.Fock.OscillatorPair).

Part of: Harmonic highest vectors for (U(p,q), U(n)) give holomorphic vectors (known result; see
Lib.Weil.Lift.Staircase).

This file: Reproducing formula by theta lifts to large definite groups; holomorphic determinant
vectors.
```

**Imports**  [`Lib.Cohomology.Etale.TestRings`](Lib.Cohomology.md#libcohomologyetaletestrings), [`Lib.GaloisRep.EvenRank.ThetaLift`](Lib.GaloisRep.md#libgaloisrepevenrankthetalift)

**Used by**  [`New.Rows.NaturalFormNear`](New.Rows.md#newrowsnaturalformnear)
