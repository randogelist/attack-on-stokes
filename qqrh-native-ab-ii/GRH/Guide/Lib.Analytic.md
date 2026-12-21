# Lib.Analytic

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## Lib.Analytic.Landau.PolarLandau

[Source](../../GRH/src/Lib/Analytic/Landau/PolarLandau.lean) · 129 lines in the indexed edition

```text
Known result: Landau's lemma on Dirichlet integrals of one sign. The form here allows real
simple poles of non-negative residue. It concludes that no pole lies right of the exponent of the
one-sided bound. Source: Montgomery and Vaughan, Multiplicative Number Theory I, 2007, Lemma 15.1
(Widder, The Laplace Transform, 1941, II Thm 5b).

This file: Landau's lemma for one-sided bounds; Laplace transforms of
powers; logarithmic derivatives of
L-functions.
```

**Imports**  [`Lib.General.NumberTheory.QuadFieldSplitting`](Lib.General.md#libgeneralnumbertheoryquadfieldsplitting)

**Used by**  [`New.Endgame.PrimeError`](New.Endgame.md#newendgameprimeerror), [`Lib.Analytic.Primes.AuxiliaryPrimes`](Lib.Analytic.md#libanalyticprimesauxiliaryprimes), [`Lib.CM.Genus.QuadraticZeta`](Lib.CM.md#libcmgenusquadraticzeta), [`Lib.SiegelWeil.OneVector.OneVector`](Lib.SiegelWeil.md#libsiegelweilonevectoronevector)

## Lib.Analytic.PolyaVinogradov.PolyaVinogradov

[Source](../../GRH/src/Lib/Analytic/PolyaVinogradov/PolyaVinogradov.lean) · 56 lines in the indexed edition

```text
Known result: the Pólya–Vinogradov inequality for sums of a non-principal Dirichlet character.
It is proved here for initial intervals only, with the explicit bound 2√q(1+log q) for any
non-principal character. The bound is obtained by sieving the inducing primitive character over
divisors. Source: Pólya 1918, Vinogradov 1918; Davenport, Multiplicative Number Theory;
Montgomery–Vaughan Thm 9.18.

This file: Pólya–Vinogradov inequality for non-principal characters; modulus of primitive Gauss
sums.
```

**Imports**  [`Lib.General.NumberTheory.ZeroSymmetry`](Lib.General.md#libgeneralnumbertheoryzerosymmetry)

**Used by**  [`Lib.Analytic.DirichletTheta.MellinTheta`](Lib.Analytic.md#libanalyticdirichletthetamellintheta)

## Lib.Analytic.DirichletTheta.MellinTheta

[Source](../../GRH/src/Lib/Analytic/DirichletTheta/MellinTheta.lean) · 170 lines in the indexed edition

```text
Known result: the transformation formula and the Mellin transform of the theta series of a
Dirichlet character. The transformation is proved only in absolute value, so no root number appears,
first for any non-principal character against its finite Fourier transform and then for a primitive
character against itself. The Mellin formula holds for any bounded coefficients to the right of 1
and for such characters to the right of 0. Source: Davenport, Multiplicative Number Theory;
Montgomery–Vaughan ch. 10.

This file: Gaussian theta series of a character: Poisson symmetry, Mellin transform is Gamma times
L.
```

**Imports**  [`Lib.Analytic.PolyaVinogradov.PolyaVinogradov`](Lib.Analytic.md#libanalyticpolyavinogradovpolyavinogradov)

**Used by**  [`Lib.Analytic.Primes.AuxiliaryPrimes`](Lib.Analytic.md#libanalyticprimesauxiliaryprimes)

## Lib.Analytic.Primes.AuxiliaryPrimes

[Source](../../GRH/src/Lib/Analytic/Primes/AuxiliaryPrimes.lean) · 114 lines in the indexed edition

```text
Known result: A prime in a long window (weak form of the Siegel-Walfisz theorem). From a small
zero-free disc at 1, this file only finds one prime congruent to 1 modulo a power of a fixed
multiple of 4, with its logarithm in a long window. It gives no asymptotic count. Source: Montgomery
and Vaughan, Multiplicative Number Theory I, 2007, Cor. 11.19.

This file: A prime 1 modulo M^k with logarithm in a long window; zero-free disc.
```

**Imports**  [`Lib.Analytic.DirichletTheta.MellinTheta`](Lib.Analytic.md#libanalyticdirichletthetamellintheta), [`Lib.Analytic.Landau.PolarLandau`](Lib.Analytic.md#libanalyticlandaupolarlandau)

**Used by**  [`Lib.Analytic.QuadraticTwist.ZeroFreeTwist`](Lib.Analytic.md#libanalyticquadratictwistzerofreetwist)

## Lib.Analytic.QuadraticTwist.ZeroFreeTwist

[Source](../../GRH/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean) · 200 lines in the indexed edition

```text
Known result: Zero density for quadratic twists by mean values over real characters. This file
only finds one prime in a given class whose quadratic twists have no zero up to a given height right
of a line beyond the critical line. The proof uses a three-lines argument and a smoothed mean square
of Jacobi symbol sums. Source: Jutila, On mean values of Dirichlet polynomials with real characters,
Acta Arith. 27 (1975) 191-198.

This file: Some prime in a class has quadratic twists zero-free on a half-strip; three lines.
```

**Imports**  [`Lib.Analytic.Primes.AuxiliaryPrimes`](Lib.Analytic.md#libanalyticprimesauxiliaryprimes)

**Used by**  [`New.Endgame.OneSidedCriterion`](New.Endgame.md#newendgameonesidedcriterion)
