# Lib.Adelic

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## Lib.Adelic.Adeles.CoprimeValuation

[Source](../../GRH/src/Lib/Adelic/Adeles/CoprimeValuation.lean) · 267 lines in the indexed edition

```text
Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
(known result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Places, completions, adeles, integral adeles, maps under field embeddings, CM
conjugation.
```

**Imports**  [`Lib.General.LinearAlgebra.Base`](Lib.General.md#libgenerallinearalgebrabase)

**Used by**  [`Lib.General.NumberTheory.Embeddings`](Lib.General.md#libgeneralnumbertheoryembeddings), [`Lib.Adelic.Adeles.AdeleTopology`](Lib.Adelic.md#libadelicadelesadeletopology), [`Lib.PadicHodge.Crystalline.NonUnitalUnits`](Lib.PadicHodge.md#libpadichodgecrystallinenonunitalunits), [`Lib.ClassField.Places.Places`](Lib.ClassField.md#libclassfieldplacesplaces)

## Lib.Adelic.Adeles.AdeleTopology

[Source](../../GRH/src/Lib/Adelic/Adeles/AdeleTopology.lean) · 157 lines in the indexed edition

```text
Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
(known result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Topology of completions and finite adeles: local compactness, density of field,
conjugation.
```

**Imports**  [`Lib.Adelic.Adeles.CoprimeValuation`](Lib.Adelic.md#libadelicadelescoprimevaluation), [`Lib.General.Analysis.OstrowskiTaussky`](Lib.General.md#libgeneralanalysisostrowskitaussky)

**Used by**  [`Lib.Adelic.Adeles.AdeleIdempotent`](Lib.Adelic.md#libadelicadelesadeleidempotent), [`Lib.Adelic.Adeles.AdditiveCharDefs`](Lib.Adelic.md#libadelicadelesadditivechardefs)

## Lib.Adelic.Adeles.AdeleIdempotent

[Source](../../GRH/src/Lib/Adelic/Adeles/AdeleIdempotent.lean) · 75 lines in the indexed edition

```text
Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
(known result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Idempotents of sets of places, reduction maps, conjugation on integral finite adeles.
```

**Imports**  [`Lib.Adelic.Adeles.AdeleTopology`](Lib.Adelic.md#libadelicadelesadeletopology)

**Used by**  [`Lib.GaloisRep.Hilbert90.TameDescent`](Lib.GaloisRep.md#libgaloisrephilbert90tamedescent), [`Lib.ClassField.HeckeL.EulerProduct`](Lib.ClassField.md#libclassfieldheckeleulerproduct), [`Lib.General.Algebra.InertResidue`](Lib.General.md#libgeneralalgebrainertresidue), [`Lib.Adelic.Adeles.LocalComponents`](Lib.Adelic.md#libadelicadeleslocalcomponents), [`Lib.Shimura.Uniformisation.Frames`](Lib.Shimura.md#libshimurauniformisationframes)

## Lib.Adelic.Hecke.HeckeBasic

[Source](../../GRH/src/Lib/Adelic/Hecke/HeckeBasic.lean) · 97 lines in the indexed edition

```text
Part of: Abstract Hecke operators of a pair (G,K), level eigenspaces, weighted class sums (known
result; see Lib.Adelic.Hecke.ClassMean).

This file: Abstract Hecke operators of (G,K): coset sums, functoriality, composition as
convolution.
```

**Imports**  [`Lib.General.LinearAlgebra.PartialDerivComm`](Lib.General.md#libgenerallinearalgebrapartialderivcomm)

**Used by**  [`Lib.General.LinearAlgebra.ColumnLattices`](Lib.General.md#libgenerallinearalgebracolumnlattices)

## Lib.Adelic.Witt.FrameAction

[Source](../../GRH/src/Lib/Adelic/Witt/FrameAction.lean) · 182 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

Part of: Witt's extension theorem for hermitian forms; unimodular lattices; Iwasawa decomposition
(known result; see Lib.SiegelWeil.SingularForms.AdaptedHom).

This file: Left invertible and primitive matrices, hermitian symmetry, quasi-reflections. Hermite
normal form over valuation-like pairs of rings; primitive bases of flags. Witt's extension theorem
for hermitian forms over a field, by quasi-reflections. Action of the unipotent subgroups on the
frame; transformation of the Gram matrix.
```

**Imports**  [`Lib.General.LinearAlgebra.ColumnLattices`](Lib.General.md#libgenerallinearalgebracolumnlattices)

**Used by**  [`Lib.DiscreteSeries.Bruhat.EichlerMaps`](Lib.DiscreteSeries.md#libdiscreteseriesbruhateichlermaps), [`Lib.GLn.Branching.BranchingVector`](Lib.GLn.md#libglnbranchingbranchingvector), [`Lib.General.Topology.LocalDefs`](Lib.General.md#libgeneraltopologylocaldefs), [`Lib.DiscreteSeries.Bruhat.FloorGroups`](Lib.DiscreteSeries.md#libdiscreteseriesbruhatfloorgroups), [`New.Core.ModuleIndex`](New.Core.md#newcoremoduleindex), [`Lib.General.Algebra.FittingDuality`](Lib.General.md#libgeneralalgebrafittingduality)

## Lib.Adelic.Adeles.AdelicAbs

[Source](../../GRH/src/Lib/Adelic/Adeles/AdelicAbs.lean) · 39 lines in the indexed edition

```text
Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
(known result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Modulus of an idele: multiplicativity, continuity, product formula, invariance under
conjugation.
```

**Imports**  [`Lib.ClassField.HeckeL.EulerProduct`](Lib.ClassField.md#libclassfieldheckeleulerproduct)

**Used by**  [`Lib.Adelic.Adeles.AdelicModulus`](Lib.Adelic.md#libadelicadelesadelicmodulus)

## Lib.Adelic.Adeles.AdditiveCharDefs

[Source](../../GRH/src/Lib/Adelic/Adeles/AdditiveCharDefs.lean) · 70 lines in the indexed edition

```text
Part of: Self-duality of a number field in its adeles; strong approximation; Poisson inequality
(known result; see Lib.Adelic.Adeles.OneSidedPoisson).

This file: Standard additive character of the adeles; normalised Haar measures; topological
instances.
```

**Imports**  [`Lib.General.Groups.ValuationPair`](Lib.General.md#libgeneralgroupsvaluationpair), [`Lib.Adelic.Adeles.AdeleTopology`](Lib.Adelic.md#libadelicadelesadeletopology)

**Used by**  [`Lib.Adelic.Unitary.SpaceDefs`](Lib.Adelic.md#libadelicunitaryspacedefs), [`Lib.Shimura.ComplexTheta.ThetaDimension`](Lib.Shimura.md#libshimuracomplexthetathetadimension), [`Lib.General.NumberTheory.LocalProduct`](Lib.General.md#libgeneralnumbertheorylocalproduct)

## Lib.Adelic.Unitary.SpaceDefs

[Source](../../GRH/src/Lib/Adelic/Unitary/SpaceDefs.lean) · 320 lines in the indexed edition

```text
Part of: Adelic points of unitary groups, levels and Haar measures (known result; see
Lib.Adelic.Reduction.MinkowskiSecond).

This file: Adelic unitary groups, split places, compact levels, framed hermitian spaces, lattices,
masses.
```

**Imports**  [`Lib.General.Measure.SubgroupIntegral`](Lib.General.md#libgeneralmeasuresubgroupintegral), [`Lib.Adelic.Adeles.AdditiveCharDefs`](Lib.Adelic.md#libadelicadelesadditivechardefs), [`Lib.General.LinearAlgebra.ValuedMatrix`](Lib.General.md#libgenerallinearalgebravaluedmatrix)

**Used by**  [`Lib.Adelic.Adeles.RationalPoints`](Lib.Adelic.md#libadelicadelesrationalpoints), [`Lib.Adelic.Unitary.SpaceGram`](Lib.Adelic.md#libadelicunitaryspacegram), [`Lib.Adelic.Adeles.LocalComponents`](Lib.Adelic.md#libadelicadeleslocalcomponents)

## Lib.Adelic.QuotientMeasure.PeriodicMean

[Source](../../GRH/src/Lib/Adelic/QuotientMeasure/PeriodicMean.lean) · 68 lines in the indexed edition

```text
Part of: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity (known
result; see Lib.Adelic.QuotientMeasure.Unimodular).

This file: Haar mean of periodic functions on a compact quotient; invariance, iteration, change of
group.
```

**Imports**  [`Lib.Weil.Construction.SubmoduleNormedSpace`](Lib.Weil.md#libweilconstructionsubmodulenormedspace), [`Lib.DiscreteSeries.CuspKernel.CircleMean`](Lib.DiscreteSeries.md#libdiscreteseriescuspkernelcirclemean)

**Used by**  [`Lib.General.Analysis.FundamentalDomain`](Lib.General.md#libgeneralanalysisfundamentaldomain)

## Lib.Adelic.QuotientMeasure.Packing

[Source](../../GRH/src/Lib/Adelic/QuotientMeasure/Packing.lean) · 140 lines in the indexed edition

```text
General lemmas of real and complex analysis (textbook or folklore).

Part of: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity (known
result; see Lib.Adelic.QuotientMeasure.Unimodular).

This file: Quotient integral via weights: independence of the weight and Weil's unfolding
formula.
```

**Imports**  [`Lib.General.Measure.SubgroupIntegral`](Lib.General.md#libgeneralmeasuresubgroupintegral)

**Used by**  [`Lib.Adelic.QuotientMeasure.Unimodular`](Lib.Adelic.md#libadelicquotientmeasureunimodular)

## Lib.Adelic.QuotientMeasure.Unimodular

[Source](../../GRH/src/Lib/Adelic/QuotientMeasure/Unimodular.lean) · 190 lines in the indexed edition

```text
Known result: invariant integration on a quotient (Weil's formula), unfolding and unimodularity.
For second countable groups, the quotient integral is integration against a measurable weight of
total mass one on each orbit, so no orbit space or section is needed to define it. Two vanishing
lemmas avoid unimodularity. Source: O. Kallenberg, Invariant measures and disintegrations with
applications to Palm and related kernels, Probab. Theory Related Fields 139 (2007) 285-310, Lemma
2.1 and Theorem 2.4 (as cited in D. Gentner, G. Last, Math. Z. 267 (2011), §2); for the classical
form, N. Bourbaki, Intégration VII, 1963.

Known result: Transference theorem comparing the covering radius of a lattice with the first minimum
of its dual. It is proved here with constant n squared in place of n/2, for any subgroup of a
Euclidean space whose dual has no short vector, by projecting along a short vector. It is applied to
hermitian lattices to give short bases. Source: Lagarias-Lenstra-Schnorr, Korkin-Zolotarev bases and
successive minima of a lattice and its reciprocal lattice, Combinatorica 10 (1990), 333–348 (sharp
form in Banaszczyk, Math. Ann. 296 (1993)).

This file: Proper actions have cutoff weights; discrete subgroups; unfolding a sum over a lattice.
Covering radius of a subgroup at most n² over the first minimum of its dual. Quotient measure under
equivariant measure-preserving maps and right translation. Groups with a lattice are unimodular;
cocompact discrete subgroups have finite covolume.
```

**Imports**  [`Lib.Adelic.QuotientMeasure.Packing`](Lib.Adelic.md#libadelicquotientmeasurepacking), [`Lib.DiscreteSeries.CuspKernel.CircleMean`](Lib.DiscreteSeries.md#libdiscreteseriescuspkernelcirclemean)

**Used by**  [`Lib.General.Analysis.FundamentalDomain`](Lib.General.md#libgeneralanalysisfundamentaldomain), [`Lib.Adelic.QuotientMeasure.IwasawaIntegration`](Lib.Adelic.md#libadelicquotientmeasureiwasawaintegration)

## Lib.Adelic.Adeles.RationalPoints

[Source](../../GRH/src/Lib/Adelic/Adeles/RationalPoints.lean) · 203 lines in the indexed edition

```text
Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
(known result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Number field is a discrete cocompact lattice of covolume one in its adeles. Relative
different and discriminant of CM fields with 5040th roots; trace, norm, real embedding. Rational
points embed injectively and discretely in the adelic unitary group.
```

**Imports**  [`Lib.Adelic.Unitary.SpaceDefs`](Lib.Adelic.md#libadelicunitaryspacedefs), [`Lib.General.Analysis.FundamentalDomain`](Lib.General.md#libgeneralanalysisfundamentaldomain)

**Used by**  [`Lib.Adelic.Adeles.AdelicModulus`](Lib.Adelic.md#libadelicadelesadelicmodulus), [`Lib.ClassField.Places.AdeleNorm`](Lib.ClassField.md#libclassfieldplacesadelenorm), [`Lib.Adelic.Adeles.AdditiveCharBasic`](Lib.Adelic.md#libadelicadelesadditivecharbasic), [`Lib.GLn.SchurModule.WeightRepBasic`](Lib.GLn.md#libglnschurmoduleweightrepbasic)

## Lib.Adelic.Unitary.SpaceGram

[Source](../../GRH/src/Lib/Adelic/Unitary/SpaceGram.lean) · 46 lines in the indexed edition

```text
Part of: Adelic points of unitary groups, levels and Haar measures (known result; see
Lib.Adelic.Reduction.MinkowskiSecond).

This file: Gram matrix of an adelically framed hermitian space is invertible and hermitian.
```

**Imports**  [`Lib.Weil.GaussSum.LocalHomUnit`](Lib.Weil.md#libweilgausssumlocalhomunit), [`Lib.Adelic.Unitary.SpaceDefs`](Lib.Adelic.md#libadelicunitaryspacedefs)

**Used by**  [`Lib.Weil.Construction.GaussSumSign`](Lib.Weil.md#libweilconstructiongausssumsign), [`Lib.General.LinearAlgebra.ElementOfMatrix`](Lib.General.md#libgenerallinearalgebraelementofmatrix)

## Lib.Adelic.Adeles.AdelicModulus

[Source](../../GRH/src/Lib/Adelic/Adeles/AdelicModulus.lean) · 92 lines in the indexed edition

```text
Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
(known result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Haar modulus of ideles and adelic matrices is the adelic absolute value.
```

**Imports**  [`Lib.Adelic.Adeles.AdelicAbs`](Lib.Adelic.md#libadelicadelesadelicabs), [`Lib.Adelic.Adeles.RationalPoints`](Lib.Adelic.md#libadelicadelesrationalpoints), [`Lib.General.Algebra.GeneralisedIndex`](Lib.General.md#libgeneralalgebrageneralisedindex), [`Lib.Weil.DualPair.Kronecker`](Lib.Weil.md#libweildualpairkronecker), [`Lib.General.Algebra.InertResidue`](Lib.General.md#libgeneralalgebrainertresidue)

**Used by**  [`Lib.Adelic.Witt.SpaceOperations`](Lib.Adelic.md#libadelicwittspaceoperations), [`Lib.Weil.Unramified.HeckeGL`](Lib.Weil.md#libweilunramifiedheckegl), [`Lib.Adelic.Adeles.NormAbsValue`](Lib.Adelic.md#libadelicadelesnormabsvalue), [`Lib.ClassField.HeckeL.IdelicThetaSum`](Lib.ClassField.md#libclassfieldheckelidelicthetasum)

## Lib.Adelic.Witt.SpaceOperations

[Source](../../GRH/src/Lib/Adelic/Witt/SpaceOperations.lean) · 218 lines in the indexed edition

```text
Part of: Witt's extension theorem for hermitian forms; unimodular lattices; Iwasawa
decomposition (known result; see Lib.SiegelWeil.SingularForms.AdaptedHom).

Part of: Adelic points of unitary groups, levels and Haar measures (known result; see
Lib.Adelic.Reduction.MinkowskiSecond).

This file: Witt's extension theorem for primitive frames over integral finite adeles, unramified CM
case. Unimodular hermitian forms over integral adeles have orthonormal bases; real units are norms.
Orthogonal sums, negatives, reindexing, moving of framed hermitian spaces and their adelic
groups.
```

**Imports**  [`Lib.GaloisRep.Hilbert90.UnitaryHilbert90`](Lib.GaloisRep.md#libgaloisrephilbert90unitaryhilbert90), [`Lib.DiscreteSeries.Bruhat.EichlerMaps`](Lib.DiscreteSeries.md#libdiscreteseriesbruhateichlermaps), [`Lib.Adelic.Adeles.AdelicModulus`](Lib.Adelic.md#libadelicadelesadelicmodulus)

**Used by**  [`Lib.LocalGL.Shintani.LabelCharacters`](Lib.LocalGL.md#liblocalglshintanilabelcharacters), [`Lib.Adelic.Reduction.MinkowskiSecond`](Lib.Adelic.md#libadelicreductionminkowskisecond), [`Lib.Weil.Construction.FiniteMultiplier`](Lib.Weil.md#libweilconstructionfinitemultiplier), [`Lib.Adelic.Witt.MaximalCompact`](Lib.Adelic.md#libadelicwittmaximalcompact), [`Lib.General.LinearAlgebra.PartnerAlgebra`](Lib.General.md#libgenerallinearalgebrapartneralgebra)

## Lib.Adelic.Hecke.ClassMean

[Source](../../GRH/src/Lib/Adelic/Hecke/ClassMean.lean) · 183 lines in the indexed edition

```text
Known result: Abstract Hecke operators of a pair (G,K), level eigenspaces and weighted class
sums. Here the operator of any function on finitely many cosets gK acts on any representation over
any commutative semiring, with no Hecke ring and no Haar measure. The same sums can therefore be
read in rings of integers and under field automorphisms. Source: G. Shimura, Introduction to the
Arithmetic Theory of Automorphic Functions (1971), ch. 3; B. Gross, Algebraic modular forms, Israel
J. Math. 113 (1999) 61-93; M. Greenberg and J. Voight, Lattice methods for algebraic modular forms
on classical groups, arXiv 1209.2460.

This file: Integral over double cosets as automorphism-weighted class sum; level change; smooth
vectors.
```

**Imports**  [`Lib.General.Measure.SubgroupIntegral`](Lib.General.md#libgeneralmeasuresubgroupintegral)

**Used by**  [`Lib.General.Groups.CompactMean`](Lib.General.md#libgeneralgroupscompactmean), [`Lib.GaloisRep.BaseChange.OrbitClassSum`](Lib.GaloisRep.md#libgaloisrepbasechangeorbitclasssum), [`Lib.Adelic.CuspForms.DeltaForms`](Lib.Adelic.md#libadeliccuspformsdeltaforms)

## Lib.Adelic.Adeles.LocalComponents

[Source](../../GRH/src/Lib/Adelic/Adeles/LocalComponents.lean) · 151 lines in the indexed edition

```text
Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
(known result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Principal congruence subgroups form a neighbourhood basis of 1 in finite adelic GL_n.
Local components of finite adelic unitary group; GL_n at split places; restricted product API.
```

**Imports**  [`Lib.Adelic.Unitary.SpaceDefs`](Lib.Adelic.md#libadelicunitaryspacedefs), [`Lib.Adelic.Adeles.AdeleIdempotent`](Lib.Adelic.md#libadelicadelesadeleidempotent)

**Used by**  [`Lib.Adelic.Unitary.CongruenceLevel`](Lib.Adelic.md#libadelicunitarycongruencelevel), [`Lib.GaloisRep.BaseChange.OrbitClassSum`](Lib.GaloisRep.md#libgaloisrepbasechangeorbitclasssum), [`Lib.ClassField.Places.SelmerDefs`](Lib.ClassField.md#libclassfieldplacesselmerdefs)

## Lib.Adelic.Unitary.CongruenceLevel

[Source](../../GRH/src/Lib/Adelic/Unitary/CongruenceLevel.lean) · 384 lines in the indexed edition

```text
Known result: congruence subgroups and level structures of adelic groups. Here levels are taken
in the unitary group of the identity form. They are preimages of subgroups of the reductions at
finitely many split places, or principal levels of a global modulus. Source: V. Platonov, A.
Rapinchuk, ch. 3 and 5; B. H. Gross, Algebraic modular forms, Israel J. Math. 113 (1999) 61-93.

Known result: the Iwasawa–Bruhat decomposition of GL_n over a local field, and the Iwahori
factorisation. Row operations write every element as unitriangular times monomial times an element
of the pro-p Iwahori group, and that group factors into upper and lower parts. Only existence is
proved, with no double cosets of the Iwahori group and no uniqueness. Source: Iwahori–Matsumoto,
Publ. IHES 25 (1965); Casselman, Introduction to admissible representations of p-adic groups: GL_n
(notes), §13.

Part of: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t I
(known result; see Lib.LocalGL.Tadic.ChainLemma).

This file: Reduction maps, principal levels, levels cut out by reductions at split places; index.
Parahoric and pro-p Iwahori groups, dominant cone, exponents, multiplicativity of U-operators.
Principal congruence subgroups: neighbourhood basis, index bound, quotients of profinite
integers.
```

**Imports**  [`Lib.General.Groups.CompactMean`](Lib.General.md#libgeneralgroupscompactmean), [`Lib.General.LinearAlgebra.ColumnLattices`](Lib.General.md#libgenerallinearalgebracolumnlattices), [`Lib.Adelic.Adeles.LocalComponents`](Lib.Adelic.md#libadelicadeleslocalcomponents)

**Used by**  [`Lib.Weil.Unramified.HeckeGL`](Lib.Weil.md#libweilunramifiedheckegl), [`Lib.General.NumberTheory.UpsilonValues`](Lib.General.md#libgeneralnumbertheoryupsilonvalues), [`Lib.General.Groups.CyclicSubrep`](Lib.General.md#libgeneralgroupscyclicsubrep)

## Lib.Adelic.Reduction.MinkowskiSecond

[Source](../../GRH/src/Lib/Adelic/Reduction/MinkowskiSecond.lean) · 201 lines in the indexed edition

```text
Known result: adelic points of unitary groups, levels and Haar measures. Here a hermitian space
comes with an adelic frame to a fixed diagonal form that is the identity at all finite places. Hence
all spaces of one signature share one adelic group. Source: V. Platonov, A. Rapinchuk, Algebraic
Groups and Number Theory, 1994, ch. 5.

Part of: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski theorems
(known result; see Lib.Adelic.Reduction.Defs).

This file: A nonzero algebraic integer has a conjugate of modulus at least one. Adelic Blichfeldt
count and Minkowski's first theorem with multiplicity. First minimum, height, moderate growth, rapid
decay, dilations along an isotropic subspace. Adelic unitary group closed in matrices; definite
rational points discrete in finite part. Adelic Minkowski second theorem with crude constant;
counting field points in dilated boxes.
```

**Imports**  [`Lib.GaloisRep.BaseChange.OrbitClassSum`](Lib.GaloisRep.md#libgaloisrepbasechangeorbitclasssum), [`Lib.Adelic.Witt.SpaceOperations`](Lib.Adelic.md#libadelicwittspaceoperations)

**Used by**  [`Lib.Adelic.Unitary.SpaceBasic`](Lib.Adelic.md#libadelicunitaryspacebasic), [`Lib.Adelic.Reduction.MahlerForms`](Lib.Adelic.md#libadelicreductionmahlerforms), [`Lib.Adelic.Landherr.WeakApprox`](Lib.Adelic.md#libadeliclandherrweakapprox)

## Lib.Adelic.Unitary.SpaceBasic

[Source](../../GRH/src/Lib/Adelic/Unitary/SpaceBasic.lean) · 75 lines in the indexed edition

```text
Supporting lemmas (textbook or folklore).

Part of: Adelic points of unitary groups, levels and Haar measures (known result; see
Lib.Adelic.Reduction.MinkowskiSecond).

This file: Basic API for rational points, block embeddings and vectors of framed hermitian
spaces.
```

**Imports**  [`Lib.Adelic.Reduction.MinkowskiSecond`](Lib.Adelic.md#libadelicreductionminkowskisecond)

**Used by**  [`Lib.Adelic.Reduction.FirstMinimum`](Lib.Adelic.md#libadelicreductionfirstminimum), [`Lib.Weil.Construction.ThetaFunctional`](Lib.Weil.md#libweilconstructionthetafunctional), [`Lib.Shimura.Uniformisation.PeriodLattice`](Lib.Shimura.md#libshimurauniformisationperiodlattice), [`Lib.Weil.Periods.DegreeAndUnipotent`](Lib.Weil.md#libweilperiodsdegreeandunipotent)

## Lib.Adelic.Reduction.FirstMinimum

[Source](../../GRH/src/Lib/Adelic/Reduction/FirstMinimum.lean) · 86 lines in the indexed edition

```text
Part of: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski
theorems (known result; see Lib.Adelic.Reduction.Defs).

This file: First minimum of hermitian lattices: positivity, comparison, short vectors are
orthogonal.
```

**Imports**  [`Lib.Adelic.Unitary.SpaceBasic`](Lib.Adelic.md#libadelicunitaryspacebasic)

**Used by**  [`Lib.ClassField.Global.CMNorms`](Lib.ClassField.md#libclassfieldglobalcmnorms), [`Lib.Adelic.Transference.MassBasic`](Lib.Adelic.md#libadelictransferencemassbasic)

## Lib.Adelic.Adeles.IdeleHilbert90

[Source](../../GRH/src/Lib/Adelic/Adeles/IdeleHilbert90.lean) · 169 lines in the indexed edition

```text
Known result: base change, discreteness and compact quotient, and the modulus for the adeles of
a number field. Base change is proved for finite adeles only, and the full adeles are those of
totally complex fields with chosen embeddings. The measure is normalised so that the field has
covolume one. Source: J. W. S. Cassels, Global Fields, in Cassels-Fröhlich, Algebraic Number Theory,
1967, ch. II §§14-16; A. Weil, Basic Number Theory, ch. IV.

This file: A minor of a generic matrix is a non-zero polynomial. Gauss q-binomial theorem as a sum
over subspaces of a finite vector space. Functoriality of places and finite adeles under field maps
and complex conjugation. Base change of finite adeles as topological modules; Galois invariants of
finite adeles. Hilbert 90 for finite ideles under a cyclic Galois action.
```

**Imports**  [`Lib.GaloisRep.Hilbert90.TameDescent`](Lib.GaloisRep.md#libgaloisrephilbert90tamedescent)

**Used by**  [`Lib.ClassField.Places.AdeleNorm`](Lib.ClassField.md#libclassfieldplacesadelenorm), [`Lib.Adelic.Adeles.MatrixApprox`](Lib.Adelic.md#libadelicadelesmatrixapprox)

## Lib.Adelic.Adeles.NormAbsValue

[Source](../../GRH/src/Lib/Adelic/Adeles/NormAbsValue.lean) · 25 lines in the indexed edition

```text
Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
(known result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: The adelic norm preserves the modulus; valuation of the local norm.
```

**Imports**  [`Lib.ClassField.Places.AdeleNorm`](Lib.ClassField.md#libclassfieldplacesadelenorm), [`Lib.Adelic.Adeles.AdelicModulus`](Lib.Adelic.md#libadelicadelesadelicmodulus)

**Used by**  [`Lib.ClassField.Global.AlbertBrauerHasseNoether`](Lib.ClassField.md#libclassfieldglobalalbertbrauerhassenoether), [`Lib.Shimura.IntegralModel.NeatLevel`](Lib.Shimura.md#libshimuraintegralmodelneatlevel)

## Lib.Adelic.Adeles.AdditiveCharBasic

[Source](../../GRH/src/Lib/Adelic/Adeles/AdditiveCharBasic.lean) · 77 lines in the indexed edition

```text
Part of: Self-duality of a number field in its adeles; strong approximation; Poisson inequality
(known result; see Lib.Adelic.Adeles.OneSidedPoisson).

This file: Standard additive character: conductor is the different, non-degeneracy, field is own
annihilator.
```

**Imports**  [`Lib.General.NumberTheory.Embeddings`](Lib.General.md#libgeneralnumbertheoryembeddings), [`Lib.Adelic.Adeles.RationalPoints`](Lib.Adelic.md#libadelicadelesrationalpoints)

**Used by**  [`Lib.Adelic.Adeles.AdeleSelfDual`](Lib.Adelic.md#libadelicadelesadeleselfdual), [`Lib.Adelic.Transference.MassBasic`](Lib.Adelic.md#libadelictransferencemassbasic), [`Lib.Shimura.IntegralModel.GroupBaseChange`](Lib.Shimura.md#libshimuraintegralmodelgroupbasechange)

## Lib.Adelic.Adeles.AdeleSelfDual

[Source](../../GRH/src/Lib/Adelic/Adeles/AdeleSelfDual.lean) · 37 lines in the indexed edition

```text
Part of: Self-duality of a number field in its adeles; strong approximation; Poisson inequality
(known result; see Lib.Adelic.Adeles.OneSidedPoisson).

This file: Rational scalars and matrices are their own annihilators in the adeles.
```

**Imports**  [`Lib.Adelic.Adeles.AdditiveCharBasic`](Lib.Adelic.md#libadelicadelesadditivecharbasic)

**Used by**  [`Lib.Adelic.Adeles.MatrixApprox`](Lib.Adelic.md#libadelicadelesmatrixapprox), [`Lib.Weil.Construction.AdelicHeisenberg`](Lib.Weil.md#libweilconstructionadelicheisenberg), [`Lib.Adelic.Adeles.OneSidedPoisson`](Lib.Adelic.md#libadelicadelesonesidedpoisson)

## Lib.Adelic.Adeles.MatrixApprox

[Source](../../GRH/src/Lib/Adelic/Adeles/MatrixApprox.lean) · 42 lines in the indexed edition

```text
Part of: Self-duality of a number field in its adeles; strong approximation; Poisson inequality
(known result; see Lib.Adelic.Adeles.OneSidedPoisson).

This file: Additive strong approximation omitting finite places; density at infinite places.
```

**Imports**  [`Lib.Adelic.Adeles.IdeleHilbert90`](Lib.Adelic.md#libadelicadelesidelehilbert90), [`Lib.Adelic.Adeles.AdeleSelfDual`](Lib.Adelic.md#libadelicadelesadeleselfdual)

**Used by**  [`Lib.ClassField.HeckeL.HeckeContinuation`](Lib.ClassField.md#libclassfieldheckelheckecontinuation), [`Lib.Shimura.Uniformisation.PeriodLattice`](Lib.Shimura.md#libshimurauniformisationperiodlattice), [`Lib.Adelic.Landherr.WeakApprox`](Lib.Adelic.md#libadeliclandherrweakapprox)

## Lib.Adelic.Cartan.ProjectiveModules

[Source](../../GRH/src/Lib/Adelic/Cartan/ProjectiveModules.lean) · 158 lines in the indexed edition

```text
Known result: Finiteness of the cokernel of the Cartan map, and Higman's criterion. It is stated
here for rational multiplicative functions on finite modules killed by a prime on which one element,
central modulo the level, fixes no nonzero vector, and projective is read as Higman's property. The
proof uses functions on two parallel affine hyperplanes, with no Brauer characters or Artin
induction. Source: J.-P. Serre, Linear Representations of Finite Groups (1977), Thm 35; for the
route by induction from cyclic subgroups in the local Euler characteristic formula, Milne,
Arithmetic Duality Theorems, I 2.10-2.12.

This file: Multiplicative function trivial on projective modules is trivial; Higman criterion,
dévissage.
```

**Imports**  [`Lib.ClassField.GaloisCohomology.DiscreteUnits`](Lib.ClassField.md#libclassfieldgaloiscohomologydiscreteunits)

**Used by**  [`Lib.ClassField.LocalDuality.RealPlaceSymbols`](Lib.ClassField.md#libclassfieldlocaldualityrealplacesymbols)

## Lib.Adelic.QuotientMeasure.IwasawaIntegration

[Source](../../GRH/src/Lib/Adelic/QuotientMeasure/IwasawaIntegration.lean) · 78 lines in the indexed edition

```text
Part of: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity (known
result; see Lib.Adelic.QuotientMeasure.Unimodular).

This file: Iwasawa integration formula; quotient integral of N-invariant functions in coordinates n
m k.
```

**Imports**  [`Lib.Adelic.QuotientMeasure.Unimodular`](Lib.Adelic.md#libadelicquotientmeasureunimodular)

**Used by**  [`Lib.Adelic.QuotientMeasure.CocompactIntegrable`](Lib.Adelic.md#libadelicquotientmeasurecocompactintegrable)

## Lib.Adelic.QuotientMeasure.CocompactIntegrable

[Source](../../GRH/src/Lib/Adelic/QuotientMeasure/CocompactIntegrable.lean) · 181 lines in the indexed edition

```text
Part of: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity (known
result; see Lib.Adelic.QuotientMeasure.Unimodular).

This file: Unfolding quotient integrals in stages; pushing quotient measures along surjections.
Unfolding a sum over an orbit or block to the stabiliser quotient. Quotient integral vanishes when
averaging eigenvalue differs from modulus, or nontrivial phase. Continuous invariant functions for
cocompact subgroups are integrable; cocompactness of products.
```

**Imports**  [`Lib.Adelic.QuotientMeasure.IwasawaIntegration`](Lib.Adelic.md#libadelicquotientmeasureiwasawaintegration)

**Used by**  [`Lib.DiscreteSeries.Haar.HaarMass`](Lib.DiscreteSeries.md#libdiscreteserieshaarhaarmass)

## Lib.Adelic.Reduction.MahlerForms

[Source](../../GRH/src/Lib/Adelic/Reduction/MahlerForms.lean) · 78 lines in the indexed edition

```text
Part of: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski
theorems (known result; see Lib.Adelic.Reduction.Defs).

This file: Field elements with bounded denominators and very small conjugates vanish. Compactness in
adelic GL_n from determinant bound; reduced bases in a compact set. Mahler-Godement criterion core:
dual reduced bases have finitely many Gram matrices, form varying.
```

**Imports**  [`Lib.Adelic.Reduction.MinkowskiSecond`](Lib.Adelic.md#libadelicreductionminkowskisecond)

**Used by**  [`Lib.Adelic.Reduction.Defs`](Lib.Adelic.md#libadelicreductiondefs), [`Lib.Adelic.Transference.MassBasic`](Lib.Adelic.md#libadelictransferencemassbasic), [`Lib.Shimura.IntegralModel.NeatLevel`](Lib.Shimura.md#libshimuraintegralmodelneatlevel)

## Lib.Adelic.Reduction.Defs

[Source](../../GRH/src/Lib/Adelic/Reduction/Defs.lean) · 220 lines in the indexed edition

```text
Known result: reduction theory, namely Mahler-Godement compactness, finite covolume and adelic
Minkowski theorems. Only unitary groups over CM fields are treated, by counting reduced bases, and
Weil's convergence criterion is given only when twice the number of vectors is below the rank.
Minkowski's second theorem and the class number come with crude explicit bounds. Source: A. Borel,
Some finiteness properties of adele groups over number fields, Publ. IHES 16 (1963), pp. 5–30,
4.5-5.8; A. Weil, Sur la formule de Siegel dans la théorie des groupes classiques, Acta Math. 113
(1965), pp. 1–87, Prop. 8; Bombieri-Vaaler, On Siegel's lemma, Invent. Math. 73 (1983).

Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms (known
result; see Lib.Adelic.CuspForms.Petersson).

This file: Haar measure on the adelic unitary group and on its automorphic quotient. Finite covolume
of unitary groups and Weil's convergence criterion for 2t < n. Automorphic functions, forms of a
type, Petersson product, theta kernels, right convolution at infinity.
```

**Imports**  [`Lib.DiscreteSeries.FlenstedJensen.RepresentationDefs`](Lib.DiscreteSeries.md#libdiscreteseriesflenstedjensenrepresentationdefs), [`Lib.Adelic.Reduction.MahlerForms`](Lib.Adelic.md#libadelicreductionmahlerforms)

**Used by**  [`Lib.Adelic.CuspForms.Definite`](Lib.Adelic.md#libadeliccuspformsdefinite)

## Lib.Adelic.Transference.MassBasic

[Source](../../GRH/src/Lib/Adelic/Transference/MassBasic.lean) · 202 lines in the indexed edition

```text
Part of: Transference theorem: covering radius of a lattice against the first minimum of its
dual (known result; see Lib.Adelic.QuotientMeasure.Unimodular).

Part of: Mass formula for unimodular hermitian lattices: ratio of consecutive masses (known result;
see Lib.SiegelWeil.Mass.MassRatio).

Part of: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski theorems
(known result; see Lib.Adelic.Reduction.Defs).

This file: Trace dual of a unimodular hermitian lattice; short bases by transference. Effective
bounded fundamental domain for a CM field in its adeles. Mahler-Godement compactness criterion for
unitary groups; finite class number for definite spaces. Mass is positive; weighted count of
norm-one vectors equals mass of rank one less.
```

**Imports**  [`Lib.Adelic.Adeles.AdditiveCharBasic`](Lib.Adelic.md#libadelicadelesadditivecharbasic), [`Lib.Adelic.Reduction.FirstMinimum`](Lib.Adelic.md#libadelicreductionfirstminimum), [`Lib.Adelic.Reduction.MahlerForms`](Lib.Adelic.md#libadelicreductionmahlerforms)

**Used by**  [`Lib.Adelic.CuspForms.Definite`](Lib.Adelic.md#libadeliccuspformsdefinite), [`New.Filling.Setup`](New.Filling.md#newfillingsetup)

## Lib.Adelic.CuspForms.Definite

[Source](../../GRH/src/Lib/Adelic/CuspForms/Definite.lean) · 73 lines in the indexed edition

```text
Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
(known result; see Lib.Adelic.CuspForms.Petersson).

Continuous automorphic functions on definite groups are rapidly decreasing, by compactness.
```

**Imports**  [`Lib.Adelic.Reduction.Defs`](Lib.Adelic.md#libadelicreductiondefs), [`Lib.Adelic.Transference.MassBasic`](Lib.Adelic.md#libadelictransferencemassbasic)

**Used by**  [`Lib.Adelic.CuspForms.RealConvolution`](Lib.Adelic.md#libadeliccuspformsrealconvolution)

## Lib.Adelic.CuspForms.RealConvolution

[Source](../../GRH/src/Lib/Adelic/CuspForms/RealConvolution.lean) · 144 lines in the indexed edition

```text
Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
(known result; see Lib.Adelic.CuspForms.Petersson).

Part of: Invariant integration on a quotient (Weil's formula), unfolding, unimodularity (known
result; see Lib.Adelic.QuotientMeasure.Unimodular).

This file: Adelic unitary groups unimodular; quotient integral on definite groups equals weighted
class sum. Right convolution at infinity: continuity, composition; discrete series kernels are cusp
kernels.
```

**Imports**  [`Lib.Adelic.CuspForms.Definite`](Lib.Adelic.md#libadeliccuspformsdefinite), [`Lib.DiscreteSeries.Rigidity.KernelFixes`](Lib.DiscreteSeries.md#libdiscreteseriesrigiditykernelfixes)

**Used by**  [`Lib.Adelic.CuspForms.Petersson`](Lib.Adelic.md#libadeliccuspformspetersson), [`Lib.Adelic.CuspForms.SmoothFormPairing`](Lib.Adelic.md#libadeliccuspformssmoothformpairing), [`New.Filling.GlobalSieve`](New.Filling.md#newfillingglobalsieve)

## Lib.Adelic.CuspForms.Petersson

[Source](../../GRH/src/Lib/Adelic/CuspForms/Petersson.lean) · 172 lines in the indexed edition

```text
Known result: rapid decay, finite dimension and Poincaré series for cusp forms, and algebraic
modular forms. Here a form is a bounded function reproduced by an integrable minimal idempotent,
with no differential equation. Cuspidality is a bound by the oscillation along unipotent orbits,
with explicit depth, and the cusp is spanned by the shortest vectors of a sorted Minkowski basis.
Source: A. Borel, Automorphic forms on reductive groups (Park City lectures), 7.6-7.9 and 8.3-8.4;
I. Satake, Caractérisation de l'espace des Spitzenformen, Sém. H. Cartan 10 (1957/58), exp. 9 bis;
R. Godement, Série de Poincaré et Spitzenformen, ibid., exp. 10; R. Godement, The spectral
decomposition of cusp forms, Proc. Sympos. Pure Math. 9 (1966) 225-234; S. Miller and W. Schmid, On
the rapid decay of cuspidal automorphic forms, Adv. Math. 231 (2012), arXiv 1106.2149; G. Muić,
Smooth cuspidal automorphic forms and integrable discrete series, arXiv 1610.05483 (cuspidality
through N. Wallach, On the constant term of a square integrable automorphic form, 1984); B. Gross,
Algebraic modular forms, Israel J. Math. 113 (1999) 61-93.

Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

This file: Every conjugate of a small ball in U(J) contains a dilation along an isotropic subspace.
After a rational translation, the pair's operator norm is bounded by a height power. Bounded forms
of integrable discrete series type are cuspidal. Petersson product: invariance, self-adjoint
projector, rank-one action on real translates of forms.
```

**Imports**  [`Lib.Adelic.CuspForms.RealConvolution`](Lib.Adelic.md#libadeliccuspformsrealconvolution)

**Used by**  [`Lib.Weil.DualPair.Lift`](Lib.Weil.md#libweildualpairlift), [`Lib.Weil.DualPair.PairReal`](Lib.Weil.md#libweildualpairpairreal), [`Lib.Adelic.CuspForms.CuspStep`](Lib.Adelic.md#libadeliccuspformscuspstep), [`Lib.Adelic.CuspForms.WeightParameter`](Lib.Adelic.md#libadeliccuspformsweightparameter), [`Lib.ClassField.HeckeCharacter.LineParabolic`](Lib.ClassField.md#libclassfieldheckecharacterlineparabolic)

## Lib.Adelic.Witt.MaximalCompact

[Source](../../GRH/src/Lib/Adelic/Witt/MaximalCompact.lean) · 20 lines in the indexed edition

```text
General lemmas of group theory (textbook or folklore).

Part of: Witt's extension theorem for hermitian forms; unimodular lattices; Iwasawa decomposition
(known result; see Lib.SiegelWeil.SingularForms.AdaptedHom).

This file: Block embedding of U(Y) into U(Y ⊕ Y'). Maximal compact subgroup of the adelic unitary
group and its compactness.
```

**Imports**  [`Lib.Adelic.Witt.SpaceOperations`](Lib.Adelic.md#libadelicwittspaceoperations), [`Lib.General.LinearAlgebra.ExpSurjective`](Lib.General.md#libgenerallinearalgebraexpsurjective)

**Used by**  [`Lib.General.Algebra.LatticeComplement`](Lib.General.md#libgeneralalgebralatticecomplement)

## Lib.Adelic.Landherr.WeakApprox

[Source](../../GRH/src/Lib/Adelic/Landherr/WeakApprox.lean) · 56 lines in the indexed edition

```text
Part of: Landherr's Hasse principle for hermitian forms; weak approximation for unitary groups
(known result; see Lib.Adelic.Landherr.Landherr).

This file: Weak approximation for unitary groups over CM fields by a Cayley-type transform.
```

**Imports**  [`Lib.Adelic.Adeles.MatrixApprox`](Lib.Adelic.md#libadelicadelesmatrixapprox), [`Lib.Adelic.Reduction.MinkowskiSecond`](Lib.Adelic.md#libadelicreductionminkowskisecond)

**Used by**  [`Lib.Weil.DualPair.PairSplitting`](Lib.Weil.md#libweildualpairpairsplitting), [`Lib.Adelic.CuspForms.ClassReps`](Lib.Adelic.md#libadeliccuspformsclassreps)

## Lib.Adelic.Landherr.SumOfTwoSquares

[Source](../../GRH/src/Lib/Adelic/Landherr/SumOfTwoSquares.lean) · 37 lines in the indexed edition

```text
Part of: Landherr's Hasse principle for hermitian forms; weak approximation for unitary groups
(known result; see Lib.Adelic.Landherr.Landherr).

This file: A totally positive element is a sum of two squares in a quadratic algebra, via
Hasse's norm theorem.
```

**Imports**  [`Lib.ClassField.Global.CMNorms`](Lib.ClassField.md#libclassfieldglobalcmnorms)

**Used by**  [`Lib.Adelic.Landherr.Landherr`](Lib.Adelic.md#libadeliclandherrlandherr)

## Lib.Adelic.Landherr.Landherr

[Source](../../GRH/src/Lib/Adelic/Landherr/Landherr.lean) · 89 lines in the indexed edition

```text
Known result: Landherr's Hasse principle for hermitian forms, and weak approximation for unitary
groups. The form here covers only adelically unimodular spaces of equal signature over a CM field
containing the roots of unity of order 5040. It is proved from Hasse's norm theorem instead of
Hasse-Minkowski, and approximation uses a Cayley transform with a norm-one scalar. Source: W.
Landherr, Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper, Abh. Math.
Sem. Hamburg 11 (1936) 245-248; M. Kneser, Lectures on Galois cohomology of classical groups, TIFR
47 (1969), §5.5.
```

**Imports**  [`Lib.Adelic.Landherr.SumOfTwoSquares`](Lib.Adelic.md#libadeliclandherrsumoftwosquares)

**Used by**  [`Lib.Weil.MixedModel.AdaptedSplitting`](Lib.Weil.md#libweilmixedmodeladaptedsplitting), [`Lib.GaloisRep.BaseChange.UnitaryRoots`](Lib.GaloisRep.md#libgaloisrepbasechangeunitaryroots)

## Lib.Adelic.Adeles.OneSidedPoisson

[Source](../../GRH/src/Lib/Adelic/Adeles/OneSidedPoisson.lean) · 41 lines in the indexed edition

```text
Known result: self-duality of a number field in its adeles, strong approximation, and the
Poisson inequality. The file treats totally complex fields, for which the field is its own
annihilator and the pairing is non-degenerate. Strong approximation omitting a nonempty set of
finite places is deduced from duality, and Poisson summation is an inequality for nonnegative lower
semicontinuous functions. Source: J. Tate, Fourier analysis in number fields and Hecke's
zeta-functions, thesis 1950, in Cassels-Fröhlich ch. XV, Theorem 4.1.4; for strong approximation,
Cassels, ch. II §15.
```

**Imports**  [`Lib.Adelic.Adeles.AdeleSelfDual`](Lib.Adelic.md#libadelicadelesadeleselfdual)

**Used by**  [`Lib.SiegelWeil.Mass.TorusMajorant`](Lib.SiegelWeil.md#libsiegelweilmasstorusmajorant), [`Lib.Shimura.IntegralModel.NeatLevel`](Lib.Shimura.md#libshimuraintegralmodelneatlevel)

## Lib.Adelic.CuspForms.CuspStep

[Source](../../GRH/src/Lib/Adelic/CuspForms/CuspStep.lean) · 146 lines in the indexed edition

```text
Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
(known result; see Lib.Adelic.CuspForms.Petersson).

This file: Parametrisation and product rule of the unipotent radical; norm bounds for integral
matrices. Deep in the cusp a cuspidal function is bounded by its oscillation, explicit depth.
```

**Imports**  [`Lib.Adelic.CuspForms.Petersson`](Lib.Adelic.md#libadeliccuspformspetersson), [`Lib.Weil.MixedModel.AdaptedSplitting`](Lib.Weil.md#libweilmixedmodeladaptedsplitting)

**Used by**  [`Lib.Adelic.CuspForms.ReproducingKernel`](Lib.Adelic.md#libadeliccuspformsreproducingkernel)

## Lib.Adelic.CuspForms.ReproducingKernel

[Source](../../GRH/src/Lib/Adelic/CuspForms/ReproducingKernel.lean) · 107 lines in the indexed edition

```text
Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
(known result; see Lib.Adelic.CuspForms.Petersson).

Part of: Comparison of simple trace formulas for unitary groups that differ only at real places
(known result; see Lib.LocalGL.TraceFormula.TraceComparison).

This file: Forms reproduced by a cusp kernel decay rapidly; finite dimension at fixed level. A
bounded Poincaré series projected term by term is a form of given level. Poincaré series of the
idempotent kernel is a form of level K.
```

**Imports**  [`Lib.Adelic.CuspForms.CuspStep`](Lib.Adelic.md#libadeliccuspformscuspstep)

**Used by**  [`Lib.Weil.Lift.Edge`](Lib.Weil.md#libweilliftedge), [`Lib.LocalGL.TraceFormula.TraceComparison`](Lib.LocalGL.md#liblocalgltraceformulatracecomparison)

## Lib.Adelic.CuspForms.DeltaForms

[Source](../../GRH/src/Lib/Adelic/CuspForms/DeltaForms.lean) · 124 lines in the indexed edition

```text
Known result: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n).
Here the form is inverse to the Fischer product up to one positive integer, which is bounded
crudely, and operator norms are bounded by singular values. Irreducibility is Schur's lemma for
U(n), which says that what commutes with the action is scalar. Source: Jantzen, Representations of
Algebraic Groups, 2nd ed. 2003; Goodman, Wallach, Symmetry, Representations, and Invariants, 2009,
ch. 5; Howe, Perspectives on invariant theory, 1995.

Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms (known
result; see Lib.Adelic.CuspForms.Petersson).

This file: Smooth vector-valued forms for a group pair and their right translation. Operator norm of
a Schur functor bounded by powers of singular values. Algebraic modular forms: delta forms, values
at class representatives, dimension at neat level.
```

**Imports**  [`Lib.Adelic.Hecke.ClassMean`](Lib.Adelic.md#libadelicheckeclassmean), [`Lib.GLn.Branching.BranchingVector`](Lib.GLn.md#libglnbranchingbranchingvector)

**Used by**  [`Lib.GLn.Dual.MixedCartan`](Lib.GLn.md#libglndualmixedcartan), [`Lib.GLn.SchurModule.WeightRepBasic`](Lib.GLn.md#libglnschurmoduleweightrepbasic), [`New.Rows.SemiInvariantNorm`](New.Rows.md#newrowssemiinvariantnorm)

## Lib.Adelic.CuspForms.ClassReps

[Source](../../GRH/src/Lib/Adelic/CuspForms/ClassReps.lean) · 121 lines in the indexed edition

```text
Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
(known result; see Lib.Adelic.CuspForms.Petersson).

This file: p-adic gauge on algebraic forms: invariance, ultrametric, integral module, weak
approximation. Norm bounded by dual functionals; triangle inequality for finite sums. Class sets,
p-integral representatives, integrality of forms supported on one class.
```

**Imports**  [`Lib.GLn.SchurModule.WeightRepBasic`](Lib.GLn.md#libglnschurmoduleweightrepbasic), [`Lib.Adelic.Landherr.WeakApprox`](Lib.Adelic.md#libadeliclandherrweakapprox)

**Used by**  [`Lib.Adelic.CuspForms.LevelForms`](Lib.Adelic.md#libadeliccuspformslevelforms), [`New.Seesaw.IntegralAway`](New.Seesaw.md#newseesawintegralaway), [`New.Core.ClassCountBound`](New.Core.md#newcoreclasscountbound), [`Lib.GaloisRep.WeightCongruence.WeightCongruence`](Lib.GaloisRep.md#libgaloisrepweightcongruenceweightcongruence)

## Lib.Adelic.CuspForms.SmoothFormPairing

[Source](../../GRH/src/Lib/Adelic/CuspForms/SmoothFormPairing.lean) · 52 lines in the indexed edition

```text
Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
(known result; see Lib.Adelic.CuspForms.Petersson).

Part of: Congruence subgroups and level structures of adelic groups (known result; see
Lib.Adelic.Unitary.CongruenceLevel).

This file: Integral elements supported off a modulus are congruent to one; block embedding. Smooth
algebraic modular forms on definite unitary groups, right translation, invariant pairing.
```

**Imports**  [`Lib.Weil.Unramified.SphericalHecke`](Lib.Weil.md#libweilunramifiedsphericalhecke), [`Lib.GLn.SchurModule.WeightRepBasic`](Lib.GLn.md#libglnschurmoduleweightrepbasic), [`Lib.Adelic.CuspForms.RealConvolution`](Lib.Adelic.md#libadeliccuspformsrealconvolution)

**Used by**  [`Lib.Adelic.CuspForms.LevelForms`](Lib.Adelic.md#libadeliccuspformslevelforms), [`Lib.Adelic.CuspForms.FormRepresentation`](Lib.Adelic.md#libadeliccuspformsformrepresentation)

## Lib.Adelic.CuspForms.LevelForms

[Source](../../GRH/src/Lib/Adelic/CuspForms/LevelForms.lean) · 235 lines in the indexed edition

```text
Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
(known result; see Lib.Adelic.CuspForms.Petersson).

This file: Algebraic modular forms on definite unitary groups: inner product, conjugate norms,
integral lattice.
```

**Imports**  [`Lib.GLn.Dual.ClassSum`](Lib.GLn.md#libglndualclasssum), [`Lib.Adelic.CuspForms.ClassReps`](Lib.Adelic.md#libadeliccuspformsclassreps), [`Lib.Adelic.CuspForms.SmoothFormPairing`](Lib.Adelic.md#libadeliccuspformssmoothformpairing), [`Lib.Weil.Unramified.UniformiserScalar`](Lib.Weil.md#libweilunramifieduniformiserscalar), [`Lib.DiscreteSeries.Holomorphic.HolomorphicChamber`](Lib.DiscreteSeries.md#libdiscreteseriesholomorphicholomorphicchamber)

**Used by**  [`Lib.ClassField.HeckeCharacter.LevelModulus`](Lib.ClassField.md#libclassfieldheckecharacterlevelmodulus)

## Lib.Adelic.CuspForms.HeckePolyEval

[Source](../../GRH/src/Lib/Adelic/CuspForms/HeckePolyEval.lean) · 7 lines in the indexed edition

```text
Set-up used by: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular
forms.

This file: Two normalisations of the Hecke polynomial are reciprocal to each other.
```

**Imports**  [`Lib.Weil.Unramified.SphericalHecke`](Lib.Weil.md#libweilunramifiedsphericalhecke)

**Used by**  [`Lib.Adelic.CuspForms.AlgebraicForms`](Lib.Adelic.md#libadeliccuspformsalgebraicforms)

## Lib.Adelic.CuspForms.WeightParameter

[Source](../../GRH/src/Lib/Adelic/CuspForms/WeightParameter.lean) · 71 lines in the indexed edition

```text
Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
(known result; see Lib.Adelic.CuspForms.Petersson).

This file: Harish-Chandra parameter versus highest weight; highest coefficient, degree and dimension
on compact unitary groups.
```

**Imports**  [`Lib.GLn.SchurModule.SchurOrthogonality`](Lib.GLn.md#libglnschurmoduleschurorthogonality), [`Lib.Adelic.CuspForms.Petersson`](Lib.Adelic.md#libadeliccuspformspetersson)

**Used by**  [`Lib.Adelic.CuspForms.AlgebraicForms`](Lib.Adelic.md#libadeliccuspformsalgebraicforms), [`Lib.DiscreteSeries.Character.WeylTrace`](Lib.DiscreteSeries.md#libdiscreteseriescharacterweyltrace)

## Lib.Adelic.CuspForms.AlgebraicForms

[Source](../../GRH/src/Lib/Adelic/CuspForms/AlgebraicForms.lean) · 104 lines in the indexed edition

```text
Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
(known result; see Lib.Adelic.CuspForms.Petersson).

This file: Forms on a definite unitary group are algebraic modular forms; integrals become class
sums.
```

**Imports**  [`Lib.Adelic.CuspForms.HeckePolyEval`](Lib.Adelic.md#libadeliccuspformsheckepolyeval), [`Lib.Adelic.CuspForms.WeightParameter`](Lib.Adelic.md#libadeliccuspformsweightparameter)

**Used by**  [`Lib.Weil.CompactLift.BranchingPeriod`](Lib.Weil.md#libweilcompactliftbranchingperiod)

## Lib.Adelic.Adeles.ExtensionByZero

[Source](../../GRH/src/Lib/Adelic/Adeles/ExtensionByZero.lean) · 32 lines in the indexed edition

```text
General lemmas of algebraic number theory (textbook or folklore).

Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus (known
result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Projection of finite adeles to finitely many places has a continuous additive section.
```

**Imports**  [`Lib.Weil.MixedModel.AdelicSum`](Lib.Weil.md#libweilmixedmodeladelicsum), [`Lib.General.NumberTheory.LocalProduct`](Lib.General.md#libgeneralnumbertheorylocalproduct)

**Used by**  [`Lib.ClassField.HeckeCharacter.LineParabolic`](Lib.ClassField.md#libclassfieldheckecharacterlineparabolic), [`Lib.Adelic.Adeles.FinitePlaceDensity`](Lib.Adelic.md#libadelicadelesfiniteplacedensity)

## Lib.Adelic.Poincare.BesselSubgroup

[Source](../../GRH/src/Lib/Adelic/Poincare/BesselSubgroup.lean) · 65 lines in the indexed edition

```text
Known result: Poincaré series along a Bessel subgroup with unfolding, and unipotent strong
approximation. Here the series is built from a Bessel function cut off by a weight for the
arithmetic unipotent group. The sum of absolute values is uniformly bounded, and the pairing with a
form unfolds to an integral over the group. Source: A. Borel, Introduction to automorphic forms,
Proc. Sympos. Pure Math. 9 (1966) (Poincaré series); V. Platonov, A. Rapinchuk, Algebraic groups and
number theory (1994) §7.1; for the set-up, W. T. Gan, B. Gross, D. Prasad, Astérisque 346 (2012).

This file: Bessel subgroup S=UH of a unitary group: normality, factorisation, additive simple-root
character.
```

**Imports**  [`Lib.DiscreteSeries.Bruhat.FloorGroups`](Lib.DiscreteSeries.md#libdiscreteseriesbruhatfloorgroups)

**Used by**  [`Lib.DiscreteSeries.Bruhat.BigCell`](Lib.DiscreteSeries.md#libdiscreteseriesbruhatbigcell)

## Lib.Adelic.Poincare.MiddleGroupEmbedding

[Source](../../GRH/src/Lib/Adelic/Poincare/MiddleGroupEmbedding.lean) · 29 lines in the indexed edition

```text
Part of: Poincaré series along a Bessel subgroup, unfolding; unipotent strong approximation
(known result; see Lib.Adelic.Poincare.BesselSubgroup).

Set-up used by: Poincaré series along a Bessel subgroup, unfolding; unipotent strong approximation.

This file: Block embedding of U(k) onto the reductive part H of the Bessel subgroup.
```

**Imports**  [`Lib.DiscreteSeries.Bruhat.BigCell`](Lib.DiscreteSeries.md#libdiscreteseriesbruhatbigcell)

**Used by**  [`Lib.DiscreteSeries.Bessel.UnipotentCoords`](Lib.DiscreteSeries.md#libdiscreteseriesbesselunipotentcoords)

## Lib.Adelic.Hecke.ClassSumBounds

[Source](../../GRH/src/Lib/Adelic/Hecke/ClassSumBounds.lean) · 25 lines in the indexed edition

```text
Part of: Abstract Hecke operators of a pair (G,K), level eigenspaces, weighted class sums (known
result; see Lib.Adelic.Hecke.ClassMean).

This file: Class sums stay integral after clearing automorphism orders; triangle inequality for
their norms.
```

**Imports**  [`Lib.Weil.Construction.FockThetaFunctions`](Lib.Weil.md#libweilconstructionfockthetafunctions), [`Lib.CM.FormalGroup.FormalHeight`](Lib.CM.md#libcmformalgroupformalheight), [`Lib.LocalGL.Green.LabelIdempotents`](Lib.LocalGL.md#liblocalglgreenlabelidempotents), [`Lib.SiegelWeil.Formula.ZeroTermHeight`](Lib.SiegelWeil.md#libsiegelweilformulazerotermheight), [`Lib.ClassField.HeckeCharacter.LevelModulus`](Lib.ClassField.md#libclassfieldheckecharacterlevelmodulus), [`Lib.Cohomology.Etale.TestRings`](Lib.Cohomology.md#libcohomologyetaletestrings)

**Used by**  [`New.Rows.LineCoordinates`](New.Rows.md#newrowslinecoordinates)

## Lib.Adelic.CuspForms.FormRepresentation

[Source](../../GRH/src/Lib/Adelic/CuspForms/FormRepresentation.lean) · 29 lines in the indexed edition

```text
Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
(known result; see Lib.Adelic.CuspForms.Petersson).

This file: Algebraic modular forms: invariant inner product, finite dimension per level.
```

**Imports**  [`Lib.Adelic.CuspForms.SmoothFormPairing`](Lib.Adelic.md#libadeliccuspformssmoothformpairing), [`Lib.GLn.SchurModule.SchurOrthogonality`](Lib.GLn.md#libglnschurmoduleschurorthogonality)

**Used by**  [`Lib.GaloisRep.LocalGlobal.LocalTranslates`](Lib.GaloisRep.md#libgaloisreplocalgloballocaltranslates)

## Lib.Adelic.Adeles.FinitePlaceDensity

[Source](../../GRH/src/Lib/Adelic/Adeles/FinitePlaceDensity.lean) · 359 lines in the indexed edition

```text
Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
(known result; see Lib.Adelic.Adeles.IdeleHilbert90).

Part of: Siegel's formula for representing a number by a hermitian form; local density bounds (known
result; see Lib.SiegelWeil.OneVector.OneVector).

This file: Product of completions at finite set S: projection, section, measure, modulus, product
formula. Finite place as one ring: volumes, content moments, cone mass bound, slab densities.
```

**Imports**  [`Lib.DiscreteSeries.Bruhat.BigCell`](Lib.DiscreteSeries.md#libdiscreteseriesbruhatbigcell), [`Lib.SiegelWeil.Mass.TorusMajorant`](Lib.SiegelWeil.md#libsiegelweilmasstorusmajorant), [`Lib.Adelic.Adeles.ExtensionByZero`](Lib.Adelic.md#libadelicadelesextensionbyzero)

**Used by**  [`New.Filling.GlobalSieve`](New.Filling.md#newfillingglobalsieve), [`New.Filling.StandardLevel`](New.Filling.md#newfillingstandardlevel)

## Lib.Adelic.CuspForms.BaseLevel

[Source](../../GRH/src/Lib/Adelic/CuspForms/BaseLevel.lean) · 185 lines in the indexed edition

```text
Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
(known result; see Lib.Adelic.CuspForms.Petersson).

Part of: Taylor–Wiles freeness at auxiliary primes, up to the orders of the stabilisers (known
result; see Lib.LocalGL.TaylorWiles.AuxPlaceOperators).

Set-up used by: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms.

This file: Isotypic spaces of Hecke eigenvalues at almost all places: independence, attached Galois
representation. Records for auxiliary Taylor-Wiles places, base level, integral lattices and
eigensystems of forms.
```

**Imports**  [`Lib.GaloisRep.Main.SphericalAllRanks`](Lib.GaloisRep.md#libgaloisrepmainsphericalallranks)

**Used by**  [`New.Selmer.HeckeStableSubspaces`](New.Selmer.md#newselmerheckestablesubspaces), [`New.Selmer.TrianglePrimes`](New.Selmer.md#newselmertriangleprimes), [`Lib.GaloisRep.LocalGlobal.TypeFrobenius`](Lib.GaloisRep.md#libgaloisreplocalglobaltypefrobenius), [`Lib.LocalGL.TaylorWiles.HeckeAlgebra`](Lib.LocalGL.md#liblocalgltaylorwilesheckealgebra)
