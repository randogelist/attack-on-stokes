# Lib.LocalGL

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## Lib.LocalGL.Green.MackeyFormula

[Source](../../GRH/src/Lib/LocalGL/Green/MackeyFormula.lean) · 298 lines in the indexed edition

```text
Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
Lib.LocalGL.Green.LabelDegree).

This file: Similarity classes of matrices, class functions, parabolic induction product, rank parts,
means. Class functions under parabolic induction form a commutative ring; constant one is
invertible. Block means (coproduct), cuspidality, inner product, adjoints, Brauer lift, cuspidal
function. Group order times a central idempotent of the group algebra is a character. Mackey
formula: block means are multiplicative for parabolic induction.
```

**Imports**  [`Lib.General.Groups.IrreducibleCharacters`](Lib.General.md#libgeneralgroupsirreduciblecharacters)

**Used by**  [`Lib.LocalGL.Green.InductionMean`](Lib.LocalGL.md#liblocalglgreeninductionmean)

## Lib.LocalGL.Green.InductionMean

[Source](../../GRH/src/Lib/LocalGL/Green/InductionMean.lean) · 55 lines in the indexed edition

```text
Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
Lib.LocalGL.Green.LabelDegree).

This file: Frobenius reciprocity between parabolic induction and block means on GL_n(F_q).
```

**Imports**  [`Lib.LocalGL.Green.MackeyFormula`](Lib.LocalGL.md#liblocalglgreenmackeyformula)

**Used by**  [`Lib.LocalGL.Green.CuspidalFunction`](Lib.LocalGL.md#liblocalglgreencuspidalfunction)

## Lib.LocalGL.Green.CuspidalFunction

[Source](../../GRH/src/Lib/LocalGL/Green/CuspidalFunction.lean) · 101 lines in the indexed edition

```text
Part of: The Brauer lift is a virtual character; cuspidal times Steinberg is induced from a
torus (known result; see Lib.LocalGL.Green.CuspidalInnerProduct).

Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
Lib.LocalGL.Green.LabelDegree).

This file: Adjoint of multiplication; it is a derivation for cuspidal functions (Zelevinsky). Möbius
function (Steinberg) lives on semisimple classes; minus the Brauer lift divided by `constOne` is
cuspidal.
```

**Imports**  [`Lib.LocalGL.Green.InductionMean`](Lib.LocalGL.md#liblocalglgreeninductionmean)

**Used by**  [`Lib.LocalGL.Green.FrobeniusOrbits`](Lib.LocalGL.md#liblocalglgreenfrobeniusorbits)

## Lib.LocalGL.Green.FrobeniusOrbits

[Source](../../GRH/src/Lib/LocalGL/Green/FrobeniusOrbits.lean) · 88 lines in the indexed edition

```text
Definitions for Green's characters of GL_n(k): τ_P, Ξ_c, labels, χ∘det, the reflection sum and
the idempotents e_c. Then general lemmas on powers and Frobenius orbits of roots (textbook or
folklore).

Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
Lib.LocalGL.Green.LabelDegree).

This file: Definitions: labels, cuspidal Green characters, their products, determinant characters,
idempotents. Roots of an irreducible polynomial over a finite field form a Frobenius orbit.
```

**Imports**  [`Lib.LocalGL.Green.CuspidalFunction`](Lib.LocalGL.md#liblocalglgreencuspidalfunction)

**Used by**  [`Lib.LocalGL.Green.CuspidalSupport`](Lib.LocalGL.md#liblocalglgreencuspidalsupport)

## Lib.LocalGL.Green.CuspidalSupport

[Source](../../GRH/src/Lib/LocalGL/Green/CuspidalSupport.lean) · 49 lines in the indexed edition

```text
General lemmas of linear algebra and matrices (textbook or folklore).

Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
Lib.LocalGL.Green.LabelDegree).

This file: Cuspidal class functions vanish unless the characteristic polynomial is a prime power.
```

**Imports**  [`Lib.General.LinearAlgebra.ValuedMatrix`](Lib.General.md#libgenerallinearalgebravaluedmatrix), [`Lib.LocalGL.Green.FrobeniusOrbits`](Lib.LocalGL.md#liblocalglgreenfrobeniusorbits)

**Used by**  [`Lib.LocalGL.Green.CuspidalAtScalars`](Lib.LocalGL.md#liblocalglgreencuspidalatscalars)

## Lib.LocalGL.Green.CuspidalAtScalars

[Source](../../GRH/src/Lib/LocalGL/Green/CuspidalAtScalars.lean) · 59 lines in the indexed edition

```text
Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
Lib.LocalGL.Green.LabelDegree).

This file: Values of Steinberg and cuspidal class functions at field elements, by generating
series.
```

**Imports**  [`Lib.LocalGL.Green.CuspidalSupport`](Lib.LocalGL.md#liblocalglgreencuspidalsupport)

**Used by**  [`Lib.LocalGL.Green.CuspidalInnerProduct`](Lib.LocalGL.md#liblocalglgreencuspidalinnerproduct), [`New.TwistedHecke.Counting`](New.TwistedHecke.md#newtwistedheckecounting)

## Lib.LocalGL.Green.CuspidalInnerProduct

[Source](../../GRH/src/Lib/LocalGL/Green/CuspidalInnerProduct.lean) · 104 lines in the indexed edition

```text
Known result: The Brauer lift is a virtual character, and cuspidal times Steinberg is induced
from a torus. Without Brauer induction, the character induced from the Coxeter torus is divided by
the Steinberg character, taken as a Möbius function on semisimple classes, compatibly with the
Galois action. Only the vanishing half of Crapo's theorem appears. Source: Green 1955, Thm 1; T. A.
Springer, Sém. Bourbaki 441 (1973/74), 1.1-1.7; for Steinberg times torus character, R. Carter,
Finite groups of Lie type (1985), 7.4.5, as cited by Hiss-Zalesski; for the vanishing of the Möbius
number off semisimple modules, P. Hall's lemma, D. Krasula, arXiv 2403.05656, Lemma 23, and H.
Crapo's complementation theorem (1966).

Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
Lib.LocalGL.Green.LabelDegree).

This file: Naming characters of F_Q^× by field elements; multiplicativity and norm compatibility.
Cuspidal character times Steinberg is induced from the Coxeter torus.
```

**Imports**  [`Lib.LocalGL.Green.CuspidalAtScalars`](Lib.LocalGL.md#liblocalglgreencuspidalatscalars)

**Used by**  [`Lib.LocalGL.Green.GreenTau`](Lib.LocalGL.md#liblocalglgreengreentau)

## Lib.LocalGL.Green.GreenTau

[Source](../../GRH/src/Lib/LocalGL/Green/GreenTau.lean) · 96 lines in the indexed edition

```text
Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
Lib.LocalGL.Green.LabelDegree).

This file: Cuspidality, independence of choices and orthogonality of the characters of irreducible
polynomials.
```

**Imports**  [`Lib.LocalGL.Green.CuspidalInnerProduct`](Lib.LocalGL.md#liblocalglgreencuspidalinnerproduct)

**Used by**  [`Lib.General.Algebra.FaithfulChar`](Lib.General.md#libgeneralalgebrafaithfulchar), [`Lib.GaloisRep.LocalGlobal.TameExponent`](Lib.GaloisRep.md#libgaloisreplocalglobaltameexponent)

## Lib.LocalGL.Green.LabelDegree

[Source](../../GRH/src/Lib/LocalGL/Green/LabelDegree.lean) · 50 lines in the indexed edition

```text
Known result: Green's characters of GL_n(F_q) and the parabolic-induction ring. Its files treat
only cuspidal characters and their products over squarefree polynomials, named through a fixed
character of the algebraic closure. It gives orthonormality, a degree bound, twisting and vanishing,
and Hall polynomials do not appear. Source: J. A. Green, The characters of the finite general linear
groups, Trans. AMS 80 (1955), Thms 2, 9, 12-14; for the ring on all matrices, Z. Chen, arXiv
2408.06191, Prop. 3.2.

This file: Induction on squarefree labels; lower bound from the degree of Green's characters.
```

**Imports**  [`Lib.General.Algebra.FaithfulChar`](Lib.General.md#libgeneralalgebrafaithfulchar)

**Used by**  [`Lib.LocalGL.Shintani.LabelCharacters`](Lib.LocalGL.md#liblocalglshintanilabelcharacters)

## Lib.LocalGL.Shintani.LabelCharacters

[Source](../../GRH/src/Lib/LocalGL/Shintani/LabelCharacters.lean) · 474 lines in the indexed edition

```text
Part of: Shintani descent for GL_n(F_q), with the lift named (known result; see
Lib.LocalGL.Shintani.ShintaniLifting).

Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
Lib.LocalGL.Green.LabelDegree).

This file: Shintani norm via `IsRootChoice`: descent keeps inner products, commutes with induction;
extension. Frobenius reciprocity for parabolic induction from several diagonal blocks. Shintani
lifts for GL_n: definition, stability under parabolic induction and pointwise operations.
Torus-induced character lifts to the semidirect product; Brauer lift has a virtual lift. Green's
characters with squarefree labels are orthonormal irreducible characters of GL_r(F_q).
```

**Imports**  [`Lib.Adelic.Witt.SpaceOperations`](Lib.Adelic.md#libadelicwittspaceoperations), [`Lib.LocalGL.Green.LabelDegree`](Lib.LocalGL.md#liblocalglgreenlabeldegree)

**Used by**  [`Lib.LocalGL.Green.LabelIdempotents`](Lib.LocalGL.md#liblocalglgreenlabelidempotents)

## Lib.LocalGL.Green.LabelIdempotents

[Source](../../GRH/src/Lib/LocalGL/Green/LabelIdempotents.lean) · 121 lines in the indexed edition

```text
Part of: Green's characters of GL_n(F_q) and the parabolic-induction ring (known result; see
Lib.LocalGL.Green.LabelDegree).

This file: Twisting a Green character by a determinant character scales the label's roots. Label
idempotents are orthogonal projections; they kill twisted sums over hyperplane-fixing elements.
```

**Imports**  [`Lib.LocalGL.Shintani.LabelCharacters`](Lib.LocalGL.md#liblocalglshintanilabelcharacters)

**Used by**  [`Lib.General.Groups.CentralConvolution`](Lib.General.md#libgeneralgroupscentralconvolution), [`Lib.Weil.CompactLift.RallisFormula`](Lib.Weil.md#libweilcompactliftrallisformula), [`Lib.Adelic.Hecke.ClassSumBounds`](Lib.Adelic.md#libadelicheckeclasssumbounds), [`Lib.LocalGL.Shintani.ShintaniLifting`](Lib.LocalGL.md#liblocalglshintanishintanilifting)

## Lib.LocalGL.TraceFormula.ChangingSigns

[Source](../../GRH/src/Lib/LocalGL/TraceFormula/ChangingSigns.lean) · 138 lines in the indexed edition

```text
Part of: Comparison of simple trace formulas for unitary groups that differ only at real places
(known result; see Lib.LocalGL.TraceFormula.TraceComparison).

Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number (known
result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Finitely many double cosets of frames of given signature (finite class number). Changing
real signs of elliptic classes by a global element locally a norm.
```

**Imports**  [`Lib.GaloisRep.BaseChange.BaseChangePlaces`](Lib.GaloisRep.md#libgaloisrepbasechangebasechangeplaces), [`Lib.ClassField.Global.CMNorms`](Lib.ClassField.md#libclassfieldglobalcmnorms), [`Lib.Shimura.IntegralModel.NeatLevel`](Lib.Shimura.md#libshimuraintegralmodelneatlevel)

**Used by**  [`New.Selmer.FitTwists`](New.Selmer.md#newselmerfittwists), [`Lib.LocalGL.TraceFormula.TraceComparison`](Lib.LocalGL.md#liblocalgltraceformulatracecomparison), [`Lib.Shimura.Transfer.MarkedPairs`](Lib.Shimura.md#libshimuratransfermarkedpairs)

## Lib.LocalGL.TraceFormula.TraceComparison

[Source](../../GRH/src/Lib/LocalGL/TraceFormula/TraceComparison.lean) · 267 lines in the indexed edition

```text
Known result: Comparison of simple trace formulas for unitary groups that differ only at real
places. The form here uses integrable idempotent kernels of very regular discrete series in place of
pseudo-coefficients, elliptic test functions, and a CM field containing the 5040th roots of unity
with an even number of infinite places. Convergence is obtained by packing, with no truncation and
no endoscopy. Source: Labesse, Changement de base CM et séries discrètes (2011), Thm 5.4 and its
proof; Arthur and Clozel (1989), ch. 1, Lemmas 2.4-2.6; integrable test functions as in Knightly and
Li, Traces of Hecke operators (2006).

Known result: Selberg principle, that orbital integrals of an idempotent vanish off the elliptic
set. The form here is for a minimal convolution idempotent with polynomial decay on a product of
groups U(p,q), inside the adelic orbital integral of a rational point with irreducible
characteristic polynomial. If that integral is non-zero, all eigenvalues have absolute value 1.
Source: Harish-Chandra, Discrete series II, Acta Math. 116 (1966), Thm 11; Blanc and Brylinski,
Cyclic homology and the Selberg principle, J. Funct. Anal. 109 (1992); Hochs and Wang, Orbital
integrals and K-theory classes (2019), Cor 4.8.

This file: Equal Hecke traces on unitary groups differing at real places; Selberg principle.
```

**Imports**  [`Lib.LocalGL.TraceFormula.ChangingSigns`](Lib.LocalGL.md#liblocalgltraceformulachangingsigns), [`Lib.Weil.Periods.FiniteBesselGroup`](Lib.Weil.md#libweilperiodsfinitebesselgroup), [`Lib.DiscreteSeries.Character.FormalDegree`](Lib.DiscreteSeries.md#libdiscreteseriescharacterformaldegree), [`Lib.Adelic.CuspForms.ReproducingKernel`](Lib.Adelic.md#libadeliccuspformsreproducingkernel)

**Used by**  [`New.Rows.LineCoordinates`](New.Rows.md#newrowslinecoordinates)

## Lib.LocalGL.Shintani.ShintaniLifting

[Source](../../GRH/src/Lib/LocalGL/Shintani/ShintaniLifting.lean) · 188 lines in the indexed edition

```text
Known result: Shintani descent for GL_n(F_q), with the lift named. This file treats only prime
degree, Green's characters with squarefree labels and characters of the determinant, and it gives no
bijection. One character of the semidirect product with the Galois group restricts to the lift and
is the character at the norm off it. Source: T. Shintani, J. Math. Soc. Japan 28 (1976) 396-414; A.
Silberger and E.-W. Zink, J. Algebra 319 (2008) 4147-4176, Thm 5.1; for tensor induction,
Gluck-Isaacs, Illinois J. Math. 27 (1983).

This file: Occurrence of a parabolically induced character detected on the parabolic (Frobenius
reciprocity). Lifted Green character times Steinberg is induced from the base-changed torus.
Shintani lifting in prime degree of Green's characters with squarefree labels.
```

**Imports**  [`Lib.LocalGL.Green.LabelIdempotents`](Lib.LocalGL.md#liblocalglgreenlabelidempotents)

**Used by**  [`Lib.GaloisRep.LocalGlobal.ParahoricTypeLabel`](Lib.GaloisRep.md#libgaloisreplocalglobalparahorictypelabel), [`Lib.LocalGL.Iwahori.ExponentOfLabel`](Lib.LocalGL.md#liblocalgliwahoriexponentoflabel)

## Lib.LocalGL.Iwahori.IwahoriConjugation

[Source](../../GRH/src/Lib/LocalGL/Iwahori/IwahoriConjugation.lean) · 67 lines in the indexed edition

```text
Part of: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t I
(known result; see Lib.LocalGL.Tadic.ChainLemma).

This file: Elements of I t I, t strictly dominant, are twisted-conjugate into the torus.
```

**Imports**  [`Lib.General.Groups.CyclicSubrep`](Lib.General.md#libgeneralgroupscyclicsubrep)

**Used by**  [`Lib.LocalGL.Iwahori.IwahoriInjective`](Lib.LocalGL.md#liblocalgliwahoriiwahoriinjective)

## Lib.LocalGL.Iwahori.IwahoriInjective

[Source](../../GRH/src/Lib/LocalGL/Iwahori/IwahoriInjective.lean) · 124 lines in the indexed edition

```text
Part of: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t I
(known result; see Lib.LocalGL.Tadic.ChainLemma).

This file: Conjugation of parahorics by monomial matrices; quadratic relation of the Iwahori Hecke
algebra. Some strictly dominant U-operator is injective; values of exponents on monomial
translates.
```

**Imports**  [`Lib.LocalGL.Iwahori.IwahoriConjugation`](Lib.LocalGL.md#liblocalgliwahoriiwahoriconjugation), [`Lib.GaloisRep.Main.HeckeOperatorOfFunction`](Lib.GaloisRep.md#libgaloisrepmainheckeoperatoroffunction)

**Used by**  [`Lib.LocalGL.Iwahori.HeckeCounts`](Lib.LocalGL.md#liblocalgliwahoriheckecounts), [`Lib.LocalGL.Iwahori.SortedExponents`](Lib.LocalGL.md#liblocalgliwahorisortedexponents)

## Lib.LocalGL.Iwahori.HeckeCounts

[Source](../../GRH/src/Lib/LocalGL/Iwahori/HeckeCounts.lean) · 176 lines in the indexed edition

```text
Part of: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t I
(known result; see Lib.LocalGL.Tadic.ChainLemma).

This file: Degree of I t I; spherical T_j acts on exponents by elementary symmetric functions.
```

**Imports**  [`Lib.LocalGL.Iwahori.IwahoriInjective`](Lib.LocalGL.md#liblocalgliwahoriiwahoriinjective)

**Used by**  [`Lib.GaloisRep.BaseChange.ParahoricColumns`](Lib.GaloisRep.md#libgaloisrepbasechangeparahoriccolumns)

## Lib.LocalGL.Iwahori.SortedExponents

[Source](../../GRH/src/Lib/LocalGL/Iwahori/SortedExponents.lean) · 139 lines in the indexed edition

```text
Part of: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t I
(known result; see Lib.LocalGL.Tadic.ChainLemma).

This file: Exchanging and sorting the θ_i(ϖ) of exponents (`torusChar` θ, l); eigenvectors
give exponents in unitary
representations.
```

**Imports**  [`Lib.LocalGL.Iwahori.IwahoriInjective`](Lib.LocalGL.md#liblocalgliwahoriiwahoriinjective)

**Used by**  [`Lib.GaloisRep.LocalGlobal.LocalTranslates`](Lib.GaloisRep.md#libgaloisreplocalgloballocaltranslates), [`Lib.LocalGL.Iwahori.ExponentOfLabel`](Lib.LocalGL.md#liblocalgliwahoriexponentoflabel)

## Lib.LocalGL.Iwahori.ExponentOfLabel

[Source](../../GRH/src/Lib/LocalGL/Iwahori/ExponentOfLabel.lean) · 52 lines in the indexed edition

```text
Part of: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t I
(known result; see Lib.LocalGL.Tadic.ChainLemma).

This file: Depth-zero type induced from determinant characters yields a sorted tame Iwahori
eigenvector.
```

**Imports**  [`Lib.LocalGL.Iwahori.SortedExponents`](Lib.LocalGL.md#liblocalgliwahorisortedexponents), [`Lib.LocalGL.Shintani.ShintaniLifting`](Lib.LocalGL.md#liblocalglshintanishintanilifting)

**Used by**  [`Lib.Shimura.Transfer.PELDataExistence`](Lib.Shimura.md#libshimuratransferpeldataexistence)

## Lib.LocalGL.Iwahori.HeckeOnLineStabiliser

[Source](../../GRH/src/Lib/LocalGL/Iwahori/HeckeOnLineStabiliser.lean) · 48 lines in the indexed edition

```text
Part of: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t I
(known result; see Lib.LocalGL.Tadic.ChainLemma).

This file: U operator preserves character eigenspaces of the parahoric stabilising a line.
```

**Imports**  [`Lib.GaloisRep.BaseChange.ParahoricColumns`](Lib.GaloisRep.md#libgaloisrepbasechangeparahoriccolumns)

**Used by**  [`Lib.LocalGL.Tadic.ChainLemma`](Lib.LocalGL.md#liblocalgltadicchainlemma), [`New.Patching.OnePrime`](New.Patching.md#newpatchingoneprime)

## Lib.LocalGL.Tadic.ChainLemma

[Source](../../GRH/src/Lib/LocalGL/Tadic/ChainLemma.lean) · 165 lines in the indexed edition

```text
Known result: Satake parameters of unitary unramified representations of GL_n come in strings.
There is no classification here, and for a spherical Hecke eigenvector in a smooth unitary
representation, a root c with cq not a root has |c|² ≥ q^(N-2), so |c|² q^k = q^N forces c, …,
cq^(k-1) to be roots. The same count makes the vector orthogonal to the image of a polynomial in U
when a string divides. Source: Tadić, Classification of unitary representations in irreducible
representations of general linear group (non-archimedean case), Ann. ENS 19 (1986); Bernstein,
P-invariant distributions on GL(N), LNM 1041 (1983) for the inequality at the ends of segments.

Known result: Exponents, U-operators and spherical vectors at pro-p Iwahori level, and conjugacy in
I t I. The setting here is GL_n at pro-p Iwahori level with tame characters, and eigenforms of the
operators U_t on fixed vectors replace Jacquet modules. No regularity is assumed, ties between roots
are allowed, and conjugacy is twisted by an isometric automorphism of the field. Source: Casselman,
The unramified principal series of p-adic groups I, Compositio 40 (1980), Prop. 2.4, 2.5, 3.6;
Haines–Kottwitz–Prasad, Iwahori–Hecke algebras (arXiv math/0309168) §1;
Görtz–Haines–Kottwitz–Reuman, Compositio 146 (2010), Thm 1.1.5 (conjugacy in I t I).

This file: An unramified exponent with sorted roots is non-zero on spherical vectors. Chain lemma:
spherical vector orthogonal to a polynomial in U; strings of Satake roots.
```

**Imports**  [`Lib.LocalGL.Iwahori.HeckeOnLineStabiliser`](Lib.LocalGL.md#liblocalgliwahoriheckeonlinestabiliser)

**Used by**  [`Lib.GaloisRep.EvenRank.ThetaLift`](Lib.GaloisRep.md#libgaloisrepevenrankthetalift)

## Lib.LocalGL.TaylorWiles.HeckeAlgebra

[Source](../../GRH/src/Lib/LocalGL/TaylorWiles/HeckeAlgebra.lean) · 80 lines in the indexed edition

```text
Part of: Taylor–Wiles freeness at auxiliary primes, up to the orders of the stabilisers (known
result; see Lib.LocalGL.TaylorWiles.AuxPlaceOperators).

This file: Algebra of scalar systems preserving integral forms, its action and closedness.
```

**Imports**  [`Lib.Adelic.CuspForms.BaseLevel`](Lib.Adelic.md#libadeliccuspformsbaselevel)

**Used by**  [`Lib.LocalGL.TaylorWiles.AuxPlaceOperators`](Lib.LocalGL.md#liblocalgltaylorwilesauxplaceoperators), [`New.Selmer.BaseLevelOfLabel`](New.Selmer.md#newselmerbaseleveloflabel)

## Lib.LocalGL.TaylorWiles.AuxPlaceOperators

[Source](../../GRH/src/Lib/LocalGL/TaylorWiles/AuxPlaceOperators.lean) · 127 lines in the indexed edition

```text
Known result: Taylor–Wiles freeness at auxiliary primes, up to the orders of the stabilisers.
This file treats integral forms of principal level on a definite unitary group, for any finite
subgroup of the product of the finite general linear groups at the auxiliary places. Freeness is
obtained only up to a fixed integer and is expressed as one Higman operator. Source: Taylor–Wiles,
Ann. Math. 141 (1995); Clozel–Harris–Taylor, Publ. IHES 108 (2008).

This file: Finite groups at auxiliary places act on forms; Higman operator up to stabiliser
orders.
```

**Imports**  [`Lib.LocalGL.TaylorWiles.HeckeAlgebra`](Lib.LocalGL.md#liblocalgltaylorwilesheckealgebra)

**Used by**  [`New.Patching.OnePrimeTie`](New.Patching.md#newpatchingoneprimetie)
