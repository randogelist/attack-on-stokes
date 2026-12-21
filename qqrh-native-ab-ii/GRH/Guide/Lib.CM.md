# Lib.CM

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## Lib.CM.Sigma.SigmaFunction

[Source](../../GRH/src/Lib/CM/Sigma/SigmaFunction.lean) · 179 lines in the indexed edition

```text
Part of: Sigma and theta functions of a lattice, addition and doubling formulas, uniformisation
(known result; see Lib.CM.Sigma.CurveTheta).

This file: From degree two on, theta functions have no common zero. Sigma function as odd canonical
theta function; zeros, dimension, addition formula.
```

**Imports**  [`Lib.Shimura.ComplexTheta.ThetaDimension`](Lib.Shimura.md#libshimuracomplexthetathetadimension), [`Lib.General.LinearAlgebra.HuaIntegral`](Lib.General.md#libgenerallinearalgebrahuaintegral)

**Used by**  [`Lib.CM.Sigma.CurveTheta`](Lib.CM.md#libcmsigmacurvetheta), [`Lib.Shimura.GoodReduction.ThetaOrthogonality`](Lib.Shimura.md#libshimuragoodreductionthetaorthogonality)

## Lib.CM.Sigma.CurveTheta

[Source](../../GRH/src/Lib/CM/Sigma/CurveTheta.lean) · 375 lines in the indexed edition

```text
Known result: sigma and theta functions of a lattice, addition and doubling formulas, and
uniformisation. Here sigma is the odd section of a canonical factor of automorphy rather than a
product, and the origin is moved to a point of order two. Uniformisation comes from the vanishing of
modular forms of negative weight. Source: J. Silverman, The Arithmetic of Elliptic Curves, VI, and
Advanced Topics (1994), I.5; A. Weil, Elliptic Functions according to Eisenstein and Kronecker
(1976); for uniformisation, A. Sutherland, 18.783 Lecture 15 (2023), Cor. 15.12.

Part of: Main theorem of complex multiplication for elliptic curves, soft form (known result; see
Lib.CM.FormalGroup.FormalHeight).

This file: Weierstrass functions cover the cubic; sigma doubling; zeros and derivative of ℘'. Taylor
series, normalised CM lattice, theta function and coordinates at a 2-torsion origin. Generator of
the imaginary quadratic integer ring; stability under conjugation. Lattice invariants via E4, E6,
discriminant; uniformisation of elliptic curves. CM lattices correspond to scaled fractional ideals;
existence and area formula. Theta function shifted by a two-torsion point: cubic, addition,
doubling, multiplier.
```

**Imports**  [`Lib.Shimura.ComplexTheta.CanonicalMultiplier`](Lib.Shimura.md#libshimuracomplexthetacanonicalmultiplier), [`Lib.General.NumberTheory.QuadFieldSplitting`](Lib.General.md#libgeneralnumbertheoryquadfieldsplitting), [`Lib.CM.Sigma.SigmaFunction`](Lib.CM.md#libcmsigmasigmafunction)

**Used by**  [`Lib.CM.Sigma.PadicSeriesDefs`](Lib.CM.md#libcmsigmapadicseriesdefs)

## Lib.CM.Sigma.PadicSeriesDefs

[Source](../../GRH/src/Lib/CM/Sigma/PadicSeriesDefs.lean) · 121 lines in the indexed edition

```text
Supporting lemmas (textbook or folklore).

Part of: Sigma and theta functions of a lattice, addition and doubling formulas, uniformisation
(known result; see Lib.CM.Sigma.CurveTheta).

This file: Sections of degree m on the curve: division and spanning monomials. Taylor series at 0 of
analytic functions: ring laws and injectivity. Ring of integers of C_p and inclusion of integral
power series.
```

**Imports**  [`Lib.CM.Sigma.CurveTheta`](Lib.CM.md#libcmsigmacurvetheta)

**Used by**  [`Lib.General.Algebra.JetChainRule`](Lib.General.md#libgeneralalgebrajetchainrule), [`New.Seesaw.LatticeAndTorsionDefs`](New.Seesaw.md#newseesawlatticeandtorsiondefs), [`Lib.General.Groups.IndexOfProduct`](Lib.General.md#libgeneralgroupsindexofproduct)

## Lib.CM.Genus.QuadraticZeta

[Source](../../GRH/src/Lib/CM/Genus/QuadraticZeta.lean) · 68 lines in the indexed edition

```text
Known result: the class number of an imaginary quadratic field of prime discriminant is odd. It
is stated here as bijectivity of squaring on the class group, for primes congruent to 7 modulo 8.
Source: C. F. Gauss, Disquisitiones; D. Cox, Primes of the form x²+ny² (1989), §3 and §6.

Part of: Chowla-Selberg formula in logarithmic form (known result; see
Lib.CM.FormalGroup.FormalHeight).

This file: A complex number bounded under all 2-adic identifications is algebraic. Odd class number
for prime discriminant; ramified prime; zeta factorisation of the quadratic field.
```

**Imports**  [`Lib.Analytic.Landau.PolarLandau`](Lib.Analytic.md#libanalyticlandaupolarlandau), [`Lib.GaloisRep.Main.LocalEmbedding`](Lib.GaloisRep.md#libgaloisrepmainlocalembedding)

**Used by**  [`Lib.CM.FormalGroup.FormalHeight`](Lib.CM.md#libcmformalgroupformalheight), [`New.Heights.Heights`](New.Heights.md#newheightsheights)

## Lib.CM.LocalHeight.IntegralParameter

[Source](../../GRH/src/Lib/CM/LocalHeight/IntegralParameter.lean) · 287 lines in the indexed edition

```text
Local heights and Tate's trick, and integrality of CM theta functions and torsion translates.
For prime discriminant with 2 split, all primes are covered here, including 2 and the supersingular
ones. By good reduction the naive height is exactly quadratic under doubling, so no limit is taken,
and Tate's trick bounds translates and isogeny pull-backs. Source: J. Silverman, Advanced Topics
(1994), VI; K. Bannai, S. Kobayashi, Algebraic theta functions and p-adic interpolation of
Eisenstein-Kronecker numbers, Duke Math. J. 153 (2010), 2.14-2.16; B. Mazur, J. Tate, The p-adic
sigma function, Duke Math. J. 62 (1991).

General lemmas of commutative and general algebra (textbook or folklore).

Known result: Good reduction of CM curves, and Weber's unit for discriminants 1 modulo 8. For prime
discriminant with 2 split, an explicit cubic has unit discriminant at every prime. The proof uses a
monotone quantity along the cycle of 2-isogenies, without modular polynomials or Tate modules.
Source: J. Milne, Complex Multiplication (2020); for the unit, M. Deuring, Die Klassenkörper der
komplexen Multiplikation (1958), S. Lang, Elliptic Functions, B. Birch, Weber's class invariants,
Mathematika 16 (1969).

This file: Exponential of formal series; Legendre bounds for valuations of factorials. Normalised CM
cubic has unit discriminant at every prime; ultrametric bounds. Local height of the curve; Tate's
trick under torsion translation and isogeny. Rings of integral power series in a parameter;
stability for the curve's parameter.
```

**Imports**  [`Lib.General.Algebra.AdicRingHomExt`](Lib.General.md#libgeneralalgebraadicringhomext), [`Lib.General.Algebra.JetChainRule`](Lib.General.md#libgeneralalgebrajetchainrule)

**Used by**  [`Lib.CM.LocalHeight.IsogenyIntegrality`](Lib.CM.md#libcmlocalheightisogenyintegrality)

## Lib.CM.LocalHeight.IsogenyIntegrality

[Source](../../GRH/src/Lib/CM/LocalHeight/IsogenyIntegrality.lean) · 154 lines in the indexed edition

```text
Supporting lemmas (textbook or folklore).

Part of: Local heights and Tate's trick; integrality of CM theta functions and torsion translates
(known result; see Lib.CM.LocalHeight.IntegralParameter).

Part of: Main theorem of complex multiplication for elliptic curves, soft form (known result; see
Lib.CM.FormalGroup.FormalHeight).

This file: Transport of sections and points to a Galois conjugate curve. Sections bounded by the
local height are integral in the formal parameter. Roots-of-unity filter on power series; iterating
an Artin-Schreier relation. Torsion translates and isogeny pull-backs of the CM theta function are
integral series.
```

**Imports**  [`Lib.CM.LocalHeight.IntegralParameter`](Lib.CM.md#libcmlocalheightintegralparameter)

**Used by**  [`Lib.CM.MainTheorem.ConjugateCurve`](Lib.CM.md#libcmmaintheoremconjugatecurve), [`Lib.CM.KroneckerLimit.LogTheta`](Lib.CM.md#libcmkroneckerlimitlogtheta), [`Lib.General.Algebra.BlockFittingBound`](Lib.General.md#libgeneralalgebrablockfittingbound)

## Lib.CM.MainTheorem.ConjugateCurve

[Source](../../GRH/src/Lib/CM/MainTheorem/ConjugateCurve.lean) · 105 lines in the indexed edition

```text
Part of: Main theorem of complex multiplication for elliptic curves, soft form (known result;
see Lib.CM.FormalGroup.FormalHeight).

This file: Conjugate CM curve, conjugation of isogenies, theta function and its torsion
translates.
```

**Imports**  [`Lib.CM.LocalHeight.IsogenyIntegrality`](Lib.CM.md#libcmlocalheightisogenyintegrality)

**Used by**  [`Lib.CM.FormalGroup.FormalHeight`](Lib.CM.md#libcmformalgroupformalheight)

## Lib.CM.KroneckerLimit.LogTheta

[Source](../../GRH/src/Lib/CM/KroneckerLimit/LogTheta.lean) · 196 lines in the indexed edition

```text
Known result: Kronecker's first limit formula. It is stated here with the discriminant, as a
real limit from the right for any lattice. Rows are compared with integrals by the mean value
theorem where the known proof shifts contours. Source: C. L. Siegel, Advanced Analytic Number Theory
(1961), I Thm 1; for a proof of this shape, F. Chamizo, A simple evaluation of a theta value, the
Kronecker limit formula and a formula of Ramanujan, Ramanujan J. (2022), Prop. 3.1.

Part of: Local heights and Tate's trick; integrality of CM theta functions and torsion translates
(known result; see Lib.CM.LocalHeight.IntegralParameter).

This file: Kronecker's first limit formula for any lattice, as a one-sided real limit. Teichmüller
roots of unity with their norms are p-adic limits from quadratic integers. Logarithm of theta:
second derivative, integrality of constant and of limit dilation quotients.
```

**Imports**  [`Lib.ClassField.Places.UnramifiedCharacters`](Lib.ClassField.md#libclassfieldplacesunramifiedcharacters), [`Lib.CM.LocalHeight.IsogenyIntegrality`](Lib.CM.md#libcmlocalheightisogenyintegrality)

**Used by**  [`Lib.CM.FormalGroup.FormalHeight`](Lib.CM.md#libcmformalgroupformalheight), [`Lib.CM.LocalHeight.EulerAdditionFormula`](Lib.CM.md#libcmlocalheighteuleradditionformula)

## Lib.CM.FormalGroup.FormalHeight

[Source](../../GRH/src/Lib/CM/FormalGroup/FormalHeight.lean) · 183 lines in the indexed edition

```text
Known result: Height of the formal group of a CM curve. Only upper bounds are given here, over
the integers of the p-adic complex numbers. An endomorphism of odd degree q has a unit coefficient
in degree at most q, and a vanishing Hasse invariant forces a non-split prime. Source: M. Deuring,
Die Typen der Multiplikatorenringe elliptischer Funktionenkörper (1941); J. Silverman, The
Arithmetic of Elliptic Curves, IV.7; for the Lubin-Tate form, V. Drinfeld, Elliptic modules (1974),
1.7.

Known result: the Chowla-Selberg formula in logarithmic form. It is stated here for prime
discriminant with 2 split, and the area is left in terms of the logarithmic derivative of the
L-function at 1, with no Gamma values. One unit makes the area the same for all conjugate curves.
Source: S. Chowla, A. Selberg, On Epstein's zeta-function, J. reine angew. Math. 227 (1967) 86-110;
B. Gross, On the periods of abelian varieties, arXiv 2005.04194.

Known result: the main theorem of complex multiplication for elliptic curves, in a soft form. The
statement here is only that multipliers with a cluster point in the finite adeles describe the
Galois action on torsion translates of the theta function. The adele is not identified with the
Artin map. Source: G. Shimura, Introduction to the Arithmetic Theory of Automorphic Functions
(1971), Thm 5.4; J. Milne, Complex Multiplication (2020), 9.17.

This file: Chowla-Selberg area formula for conjugates; soft CM main theorem; sums over ideal
classes. Vanishing Hasse invariant forces a non-split prime and a large coefficient. Endomorphism of
odd degree q has a unit coefficient in degree at most q.
```

**Imports**  [`Lib.CM.Genus.QuadraticZeta`](Lib.CM.md#libcmgenusquadraticzeta), [`Lib.CM.MainTheorem.ConjugateCurve`](Lib.CM.md#libcmmaintheoremconjugatecurve), [`Lib.CM.KroneckerLimit.LogTheta`](Lib.CM.md#libcmkroneckerlimitlogtheta)

**Used by**  [`New.Curve.FormalParameter`](New.Curve.md#newcurveformalparameter), [`New.Curve.PeriodDefs`](New.Curve.md#newcurveperioddefs), [`Lib.Weil.CompactLift.RallisFormula`](Lib.Weil.md#libweilcompactliftrallisformula), [`Lib.Adelic.Hecke.ClassSumBounds`](Lib.Adelic.md#libadelicheckeclasssumbounds), [`Lib.ClassField.LocalDuality.CrystallineDuality`](Lib.ClassField.md#libclassfieldlocaldualitycrystallineduality)

## Lib.CM.Reciprocity.SemilinearWeilLaw

[Source](../../GRH/src/Lib/CM/Reciprocity/SemilinearWeilLaw.lean) · 73 lines in the indexed edition

```text
Known result: the Galois action on CM theta functions and on the finite Weil representation. It
is stated here for Taylor series on a power of one CM curve, and Galois conjugation is a semilinear
map on the finite Weil representation with an explicit factor. Size bounds are added. Source: G.
Shimura, Theta functions with complex multiplication, Duke Math. J. 43 (1976) 673-696.

This file: Semilinear map intertwining Heisenberg translations intertwines the finite Weil
representation.
```

**Imports**  [`Lib.Weil.Lift.Staircase`](Lib.Weil.md#libweilliftstaircase)

**Used by**  [`New.Curve.ConjugatesOfJets`](New.Curve.md#newcurveconjugatesofjets)

## Lib.CM.LocalHeight.EulerAdditionFormula

[Source](../../GRH/src/Lib/CM/LocalHeight/EulerAdditionFormula.lean) · 47 lines in the indexed edition

```text
Part of: Local heights and Tate's trick; integrality of CM theta functions and torsion
translates (known result; see Lib.CM.LocalHeight.IntegralParameter).

This file: Integral series in the formal parameter along linear forms; Euler's addition formula.
```

**Imports**  [`Lib.CM.KroneckerLimit.LogTheta`](Lib.CM.md#libcmkroneckerlimitlogtheta)

**Used by**  [`New.Curve.KatzDivisibility`](New.Curve.md#newcurvekatzdivisibility)
