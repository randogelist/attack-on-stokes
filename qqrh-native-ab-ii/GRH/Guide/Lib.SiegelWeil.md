# Lib.SiegelWeil

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## Lib.SiegelWeil.Mass.TorusMajorant

[Source](../../GRH/src/Lib/SiegelWeil/Mass/TorusMajorant.lean) · 143 lines in the indexed edition

```text
General lemmas of measure and integration (textbook or folklore).

Part of: Mass formula for unimodular hermitian lattices: ratio of consecutive masses (known result;
see Lib.SiegelWeil.Mass.MassRatio).

This file: Scaled inverse different in self-adjoint finite adeles is a compact open subgroup.
Hermitian Gauss sums integrable over characters, bounded by a zeta value. Integrable logarithmic
majorant on a complex torus; principal ideles are discrete.
```

**Imports**  [`Lib.Adelic.Adeles.OneSidedPoisson`](Lib.Adelic.md#libadelicadelesonesidedpoisson), [`Lib.General.Algebra.LatticeComplement`](Lib.General.md#libgeneralalgebralatticecomplement), [`Lib.Weil.Construction.FiniteVacuum`](Lib.Weil.md#libweilconstructionfinitevacuum)

**Used by**  [`Lib.SiegelWeil.SingularForms.AdaptedHom`](Lib.SiegelWeil.md#libsiegelweilsingularformsadaptedhom), [`Lib.Adelic.Adeles.FinitePlaceDensity`](Lib.Adelic.md#libadelicadelesfiniteplacedensity)

## Lib.SiegelWeil.SingularForms.AdaptedHom

[Source](../../GRH/src/Lib/SiegelWeil/SingularForms/AdaptedHom.lean) · 170 lines in the indexed edition

```text
Known result: Witt's extension theorem for hermitian forms, unimodular lattices, and the Iwasawa
decomposition. Over fields the result is proved in full, by quasi-reflections. Over the integral
finite adeles it is proved by a polar decomposition, for primitive frames of the identity form over
a CM field containing the roots of unity of order 5040. Source: U. A. First, Witt's extension
theorem for quadratic spaces over semiperfect rings, J. Pure Appl. Algebra 219 (2015), Cor. 4.9,
4.11 (fields: Dieudonné, La géométrie des groupes classiques, 1955; lattices: Jacobowitz, Amer. J.
Math. 84 (1962)).

Part of: Singular forms are governed by their coefficients at unimodular indices (known result; see
Lib.SiegelWeil.SingularForms.SingularForms).

This file: Adelic Iwasawa decomposition for unitary parabolics; centre of radical and Fourier
coefficients. Fourier coefficients of automorphic functions along centre of a radical: basic laws,
inversion. Radical of a line stabiliser: modulus on hermitian matrices, cocompact rational points.
Adapted splittings pass to Hom spaces; slices there written in Kronecker frames.
```

**Imports**  [`Lib.SiegelWeil.Mass.TorusMajorant`](Lib.SiegelWeil.md#libsiegelweilmasstorusmajorant), [`Lib.Weil.DualPair.PairSplitting`](Lib.Weil.md#libweildualpairpairsplitting)

**Used by**  [`Lib.Weil.DualPair.FourierCoefficient`](Lib.Weil.md#libweildualpairfouriercoefficient), [`Lib.ClassField.HeckeCharacter.LineParabolic`](Lib.ClassField.md#libclassfieldheckecharacterlineparabolic), [`Lib.SiegelWeil.SingularForms.SingularForms`](Lib.SiegelWeil.md#libsiegelweilsingularformssingularforms)

## Lib.SiegelWeil.Formula.ZeroTermHeight

[Source](../../GRH/src/Lib/SiegelWeil/Formula/ZeroTermHeight.lean) · 190 lines in the indexed edition

```text
Part of: Siegel–Weil formula in the convergent range (known result; see
Lib.SiegelWeil.Formula.SiegelWeilFormula).

This file: Lagrangians, their zero terms, torus action and integrable bound for the theta integral.
Height bounds for zero terms under the parabolic and along the torus.
```

**Imports**  [`Lib.Weil.DualPair.ThetaIntegralLaws`](Lib.Weil.md#libweildualpairthetaintegrallaws)

**Used by**  [`Lib.SiegelWeil.Formula.SiegelSets`](Lib.SiegelWeil.md#libsiegelweilformulasiegelsets), [`Lib.Adelic.Hecke.ClassSumBounds`](Lib.Adelic.md#libadelicheckeclasssumbounds)

## Lib.SiegelWeil.Formula.SiegelSets

[Source](../../GRH/src/Lib/SiegelWeil/Formula/SiegelSets.lean) · 178 lines in the indexed edition

```text
Part of: Siegel–Weil formula in the convergent range (known result; see
Lib.SiegelWeil.Formula.SiegelWeilFormula).

Part of: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski theorems
(known result; see Lib.Adelic.Reduction.Defs).

This file: Invariant functional small against the positive Eisenstein series vanishes, by one Hecke
operator. Normal form, Siegel sets and uniform convergence of the Siegel Eisenstein series.
```

**Imports**  [`Lib.Weil.Unramified.HeckeTransfer`](Lib.Weil.md#libweilunramifiedhecketransfer), [`Lib.SiegelWeil.Formula.ZeroTermHeight`](Lib.SiegelWeil.md#libsiegelweilformulazerotermheight)

**Used by**  [`Lib.SiegelWeil.Formula.SiegelWeilFormula`](Lib.SiegelWeil.md#libsiegelweilformulasiegelweilformula)

## Lib.SiegelWeil.SingularForms.SingularForms

[Source](../../GRH/src/Lib/SiegelWeil/SingularForms/SingularForms.lean) · 317 lines in the indexed edition

```text
Known result: Singular forms are governed by their coefficients at unimodular indices. The
setting here is adelic, unitary and not holomorphic, and singularity comes from one split place.
Only the vanishing half is proved, by induction on the index of a lattice in its dual. Source: E.
Freitag, Singular Modular Forms and Theta Relations, Lecture Notes in Math. 1487, Springer 1991; see
also J.-S. Li, Automorphic forms with degenerate Fourier coefficients, Amer. J. Math. 119 (1997).

This file: Adapted hyperbolic splittings compose, reindex and factor in stages. Coefficient at a
degenerate index; definition of invariance under the radical at split places. Fourier expansion
along a larger isotropic space; coefficient vanishes with singular-index ones. Singular forms:
coefficients vanish if unimodular ones do, by induction on lattice index.
```

**Imports**  [`Lib.Weil.DualPair.PairSumNegation`](Lib.Weil.md#libweildualpairpairsumnegation), [`Lib.SiegelWeil.SingularForms.AdaptedHom`](Lib.SiegelWeil.md#libsiegelweilsingularformsadaptedhom)

**Used by**  [`Lib.SiegelWeil.StrongApproximation.EqualRankConstant`](Lib.SiegelWeil.md#libsiegelweilstrongapproximationequalrankconstant), [`Lib.Shimura.ComplexTheta.PeriodVanishing`](Lib.Shimura.md#libshimuracomplexthetaperiodvanishing)

## Lib.SiegelWeil.StrongApproximation.EqualRankConstant

[Source](../../GRH/src/Lib/SiegelWeil/StrongApproximation/EqualRankConstant.lean) · 56 lines in the indexed edition

```text
Known result: Strong approximation for isotropic unitary groups. It is stated here for functions
on the full unitary group, where invariance under rational points, a split place, the compact group
and the torus of a hyperbolic plane forces constancy. The proof uses unipotent radicals and rational
quasi-reflections. Source: M. Kneser, Starke Approximation in algebraischen Gruppen I, J. reine
angew. Math. 218 (1965); G. Shimura, Arithmetic of unitary groups, Ann. of Math. 79 (1964); survey
A. Rapinchuk, MSRI Publ. 61 (2013).

This file: Automorphic function invariant at a split place, compact group and torus is constant.
```

**Imports**  [`Lib.SiegelWeil.SingularForms.SingularForms`](Lib.SiegelWeil.md#libsiegelweilsingularformssingularforms)

**Used by**  [`Lib.Weil.MixedModel.EquivariantCoefficients`](Lib.Weil.md#libweilmixedmodelequivariantcoefficients)

## Lib.SiegelWeil.Formula.SiegelWeilFormula

[Source](../../GRH/src/Lib/SiegelWeil/Formula/SiegelWeilFormula.lean) · 103 lines in the indexed edition

```text
Known result: Siegel–Weil formula in the convergent range. Here a split space of rank 2p is
paired with a hermitian space of rank above 2p, both unimodular at every finite place, over a CM
field with the 5040th roots of unity. The Eisenstein series is a sum over Lagrangians, and the proof
uses one Hecke operator at a split place against the positive Eisenstein series. Source: A. Weil,
Sur la formule de Siegel dans la théorie des groupes classiques, Acta Math. 113 (1965), n° 52 Thm 5;
method of proof after Andrianov (1979), Harris (1981), P. Garrett, The Siegel-Weil formula in the
convergent range (notes, 2005).
```

**Imports**  [`Lib.SiegelWeil.Formula.SiegelSets`](Lib.SiegelWeil.md#libsiegelweilformulasiegelsets), [`Lib.Weil.MixedModel.EquivariantCoefficients`](Lib.Weil.md#libweilmixedmodelequivariantcoefficients)

**Used by**  [`New.Data.ChosenPlaceLevels`](New.Data.md#newdatachosenplacelevels), [`Lib.SiegelWeil.RallisInner.SharpData`](Lib.SiegelWeil.md#libsiegelweilrallisinnersharpdata), [`Lib.SiegelWeil.OneVector.OneVector`](Lib.SiegelWeil.md#libsiegelweilonevectoronevector)

## Lib.SiegelWeil.RallisInner.SharpData

[Source](../../GRH/src/Lib/SiegelWeil/RallisInner/SharpData.lean) · 484 lines in the indexed edition

```text
Known result: Rallis inner product formula by doubling. Only Weil's range is treated here, and
the forms are rapidly decreasing, not cuspidal. The boundary orbits are removed by the test datum,
and the unramified integrals are left as a convergent sum over cosets. Source: S. Rallis,
L-functions and the oscillator representation, LNM 1245 (1987); J.-S. Li, Crelle 428 (1992); unitary
unfolding written out in Y. Liu (2011) Prop 2.3 and Eischen–Harris–Li–Skinner 4.1.4.

Known result: Critical Hecke L-values of CM fields as squared norms of theta lifts from U(1).
Source: G. Shimura, On some arithmetic properties of modular forms of one and several variables,
Ann. of Math. 102 (1975); method: T. Yang, Theta liftings and Hecke L-functions, J. reine angew.
Math. 485 (1997); Harris, Li, Skinner, The Rallis inner product formula and p-adic L-functions
(2005); Finis, Ann. of Math. 163 (2006). Form here: Values at integers k at least 2. The trivial
character of U(1) is lifted to a definite U(2k), the tame Hecke character entering through the
splitting; the squared norm is an explicit constant times the L-value, the lift is integral, and
Galois conjugates belong to conjugate characters.

Part of: Non-vanishing of theta lifts in large rank (known result; see
Lib.Weil.CompactLift.RallisFormula).

Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

Part of: Joint harmonics and global theta lifts between discrete series types (known result; see
Lib.Weil.Lift.Edge).

This file: Doubling: inner product of theta lifts as integral of matrix coefficients; dual datum.
Reversing a pair: kernel equals reversed kernel with finite Fourier transformed datum. Lifts and
descents between discrete series types for families of characters; other polynomials scale. Rank-one
unramified doubling sum as Euler factor; sharpness of level data.
```

**Imports**  [`Lib.General.Groups.IndexOfProduct`](Lib.General.md#libgeneralgroupsindexofproduct), [`Lib.Weil.DualPair.Flip`](Lib.Weil.md#libweildualpairflip), [`Lib.Weil.Lift.Staircase`](Lib.Weil.md#libweilliftstaircase), [`Lib.SiegelWeil.Formula.SiegelWeilFormula`](Lib.SiegelWeil.md#libsiegelweilformulasiegelweilformula)

**Used by**  [`New.Exchange.OneSquare`](New.Exchange.md#newexchangeonesquare), [`Lib.Weil.CompactLift.RallisFormula`](Lib.Weil.md#libweilcompactliftrallisformula), [`New.Seesaw.GradingsOfY`](New.Seesaw.md#newseesawgradingsofy)

## Lib.SiegelWeil.Tower.LineGaussSum

[Source](../../GRH/src/Lib/SiegelWeil/Tower/LineGaussSum.lean) · 56 lines in the indexed edition

```text
Part of: Tower property: constant term of a theta lift along an isotropic line (known result;
see Lib.SiegelWeil.Tower.LargeSideConstantTerm).

This file: Finite part of isotropic-line term for standard ramified data is a Gauss sum.
```

**Imports**  [`Lib.Weil.MixedModel.EquivariantCoefficients`](Lib.Weil.md#libweilmixedmodelequivariantcoefficients)

**Used by**  [`Lib.SiegelWeil.Tower.LargeSideConstantTerm`](Lib.SiegelWeil.md#libsiegelweiltowerlargesideconstantterm)

## Lib.SiegelWeil.Tower.ConstantTerm

[Source](../../GRH/src/Lib/SiegelWeil/Tower/ConstantTerm.lean) · 156 lines in the indexed edition

```text
Part of: Tower property: constant term of a theta lift along an isotropic line (known result;
see Lib.SiegelWeil.Tower.LargeSideConstantTerm).

This file: Constant term of a theta integral along an isotropic line, unfolded over orbits.
```

**Imports**  [`Lib.Weil.DualPair.ThetaIntegralLaws`](Lib.Weil.md#libweildualpairthetaintegrallaws)

**Used by**  [`Lib.SiegelWeil.Tower.LargeSideConstantTerm`](Lib.SiegelWeil.md#libsiegelweiltowerlargesideconstantterm)

## Lib.SiegelWeil.Tower.LargeSideConstantTerm

[Source](../../GRH/src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean) · 157 lines in the indexed edition

```text
Tower property for the constant term of a theta lift along an isotropic line. In the literature
the lifted form is cuspidal, while here it is a character and the data are ramified. The isotropic
orbit survives as a Tate integral, so the constant term is the smaller lift times a factor whose
size is a ratio of Hecke L-values. Source: S. Rallis, On the Howe duality conjecture, Compositio
Math. 51 (1984), Thm I.1.1; unitary case C. Wu, Irreducibility of theta lifting for unitary groups,
J. Number Theory 133 (2013), Prop. 3.1.

This file: Constant term of lifted character equals smaller lift times explicit Hecke L-value
factor.
```

**Imports**  [`Lib.SiegelWeil.Tower.LineGaussSum`](Lib.SiegelWeil.md#libsiegelweiltowerlinegausssum), [`Lib.SiegelWeil.Tower.ConstantTerm`](Lib.SiegelWeil.md#libsiegelweiltowerconstantterm)

**Used by**  [`New.Exchange.LowRankIdentity`](New.Exchange.md#newexchangelowrankidentity)

## Lib.SiegelWeil.OneVector.OneVector

[Source](../../GRH/src/Lib/SiegelWeil/OneVector/OneVector.lean) · 167 lines in the indexed edition

```text
Known result: Siegel's formula for representing a number by a hermitian form, and local density
bounds. The form here is a sum of at least three norms over a CM field with enough roots of unity, a
splitting character and a self-dual lattice, and any level and test function are allowed. The
singular series is left as one adelic Fourier integral, read off the Siegel-Weil formula, and local
densities are only bounded above, by a zeta value. Source: A. Weil, Acta Math. 113 (1965), Thm 5 for
one vector; for the classical case, C. L. Siegel, Ann. of Math. 36 (1935); H. Braun, Zur Theorie der
hermitischen Formen, Abh. Math. Sem. Hamburg 14 (1941).

This file: Siegel's mean value formula for representing one number by a sum of norms.
```

**Imports**  [`Lib.Analytic.Landau.PolarLandau`](Lib.Analytic.md#libanalyticlandaupolarlandau), [`Lib.SiegelWeil.Formula.SiegelWeilFormula`](Lib.SiegelWeil.md#libsiegelweilformulasiegelweilformula)

**Used by**  [`Lib.SiegelWeil.Mass.MassRatio`](Lib.SiegelWeil.md#libsiegelweilmassmassratio), [`New.Filling.FiniteSystem`](New.Filling.md#newfillingfinitesystem)

## Lib.SiegelWeil.Mass.MassRatio

[Source](../../GRH/src/Lib/SiegelWeil/Mass/MassRatio.lean) · 39 lines in the indexed edition

```text
Known result: Mass formula for unimodular hermitian lattices, ratio of consecutive masses. This
file gives only the ratio of consecutive masses in large rank, up to an explicit error uniform among
CM fields with enough roots of unity (so unramified over the real subfield), a splitting character
and a self-dual rank-one lattice. The proof uses Siegel's formula for vectors of norm one and a
Gauss sum bound. Source: W. T. Gan, J. Hanke, J.-K. Yu, On an exact mass formula of Shimura, Duke
Math. J. 107 (2001); M. Kirschmer, Definite quadratic and hermitian forms with small class number
(2016), 4.2.7, 4.2.9.

This file: Ratio of consecutive masses of unimodular hermitian lattices, explicit error uniform in
field.
```

**Imports**  [`Lib.SiegelWeil.OneVector.OneVector`](Lib.SiegelWeil.md#libsiegelweilonevectoronevector)

**Used by**  [`Lib.Weil.CompactLift.RallisFormula`](Lib.Weil.md#libweilcompactliftrallisformula)
