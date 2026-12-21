# Lib.Cyclotomic

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## Lib.Cyclotomic.Voronoi.StickelbergerInteger

[Source](../../GRH/src/Lib/Cyclotomic/Voronoi/StickelbergerInteger.lean) · 112 lines in the indexed edition

```text
Known result: Voronoi's congruence for twisted power sums and trivial zeros of Dirichlet
L-functions. The form here is twisted by a possibly imprimitive character and stated for power sums.
One non-zero integer with an explicit size bound is divisible by the Stickelberger elements for all
primes, characters ψ with ψ(−1) = −(−1)^e, and coefficient rings. Source: K. Ireland, M. Rosen, A
Classical Introduction to Modern Number Theory, 2nd ed. 1990; for the untwisted statement also M.
Eberl, Kummer's congruence, Archive of Formal Proofs 2024.

This file: Twisted Voronoi congruence, trivial zeros, one bounded integer divisible by all
Stickelberger elements.
```

**Imports**  [`Lib.General.NumberTheory.ZeroSymmetry`](Lib.General.md#libgeneralnumbertheoryzerosymmetry)

**Used by**  [`Lib.ClassField.Places.LocalBasics`](Lib.ClassField.md#libclassfieldplaceslocalbasics)

## Lib.Cyclotomic.Kolyvagin.Components

[Source](../../GRH/src/Lib/Cyclotomic/Kolyvagin/Components.lean) · 27 lines in the indexed edition

```text
Part of: Stickelberger annihilation and Kolyvagin–Rubin bound for odd twisted components (known
result; see Lib.Cyclotomic.Kolyvagin.ComponentBound).

Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand quotient
(known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

This file: Locally constant cocycles for a character with vanishing conditions; the odd
component.
```

**Imports**  [`Lib.ClassField.Places.Conjugation`](Lib.ClassField.md#libclassfieldplacesconjugation)

**Used by**  [`Lib.ClassField.Places.LocalBasics`](Lib.ClassField.md#libclassfieldplaceslocalbasics)

## Lib.Cyclotomic.Stickelberger.GaussSums

[Source](../../GRH/src/Lib/Cyclotomic/Stickelberger/GaussSums.lean) · 131 lines in the indexed edition

```text
Known result: Stickelberger's factorisation of Gauss sums and the Davenport–Hasse product
relation. Only prime fields are treated, and characters are named by the valuation of their Gauss
sum. The product relation is proved for Jacobi-type quotients of Gauss sums and only up to a root of
unity. Source: L. Washington, Introduction to Cyclotomic Fields, 2nd ed. 1997, 6.2 and Thm 15.1; for
the product relation, H. Davenport, H. Hasse, J. reine angew. Math. 172 (1935).

This file: Valuations of Gauss sums, Jacobi-type quotients, distribution relation up to roots of
unity.
```

**Imports**  [`Lib.ClassField.Places.LocalBasics`](Lib.ClassField.md#libclassfieldplaceslocalbasics)

**Used by**  [`Lib.ClassField.GreenbergWiles.SelmerMembership`](Lib.ClassField.md#libclassfieldgreenbergwilesselmermembership)

## Lib.Cyclotomic.Kolyvagin.ComponentBound

[Source](../../GRH/src/Lib/Cyclotomic/Kolyvagin/ComponentBound.lean) · 435 lines in the indexed edition

```text
Known result: Stickelberger annihilation and the Kolyvagin–Rubin bound for odd twisted
components. Here the value is taken at a negative integer in place of zero. For an integer X
divisible by the Stickelberger elements, 4X² kills the odd component at every prime, and for large
primes ℓ at most v_ℓ(X)+1 Galois elements detect its classes. Source: J. Coates, W. Sinnott, An
analogue of Stickelberger's theorem for the higher K-groups, Invent. Math. 24 (1974) 149-162; K.
Rubin, Euler Systems, 2000, III.4, Thm 4.6.

Known result: Kolyvagin's derivative classes of the Euler system of Gauss sums. Here they carry a
Tate twist and a Dirichlet character, and they are cocycles over the rationals that vanish at one
fixed element. The file treats ramification, the Frobenius-to-inertia relation and the link of the
bottom class with the Stickelberger element. Source: K. Rubin, Kolyvagin's system of Gauss sums,
Arithmetic Algebraic Geometry (Texel 1989), Progr. Math. 89, 1991, 309-324; with a Tate twist, G.
Banaszak, W. Gajda, Euler systems for higher K-theory of number fields, J. Number Theory 58 (1996).

This file: Kolyvagin derivative cocycles of Gauss sums: ramification and the Frobenius-to-inertia
relation. Artin reciprocity and Kummer duality relations for twisted cocycles over cyclotomic
fields. Stickelberger annihilation of odd twisted classes; Kolyvagin-Rubin bound on detecting
elements.
```

**Imports**  [`Lib.PadicHodge.Crystalline.RegularityFrobenius`](Lib.PadicHodge.md#libpadichodgecrystallineregularityfrobenius), [`Lib.ClassField.GaloisCohomology.TameCocycles`](Lib.ClassField.md#libclassfieldgaloiscohomologytamecocycles)

**Used by**  [`Lib.Cyclotomic.OddSha.OddShaBound`](Lib.Cyclotomic.md#libcyclotomicoddshaoddshabound)

## Lib.Cyclotomic.OddSha.OddShaBound

[Source](../../GRH/src/Lib/Cyclotomic/OddSha/OddShaBound.lean) · 126 lines in the indexed edition

```text
Known result: Bound for the odd part of a twisted Tate–Shafarevich group of an abelian CM field.
Only an upper bound is proved here, without the main conjecture, and small primes are handled by a
crude count of ray class group generators. One non-zero integer, at most an explicit quantity times
the class number, bounds the lengths at all primes including 2. Source: B. Mazur, A. Wiles, Class
fields of abelian extensions of Q, Invent. Math. 76 (1984); C. Greither, Ann. Inst. Fourier 42
(1992), Thm 3.2.

This file: Ray class group generators detect cocycles unramified off l; crude count by Minkowski.
One non-zero integer, at most an explicit quantity times the class number, bounds lengths of odd
Tate-twisted Sha groups at all primes.
```

**Imports**  [`Lib.Cyclotomic.Kolyvagin.ComponentBound`](Lib.Cyclotomic.md#libcyclotomickolyvagincomponentbound)

**Used by**  [`New.Selmer.ReciprocityLaw`](New.Selmer.md#newselmerreciprocitylaw), [`New.Selmer.RibetElement`](New.Selmer.md#newselmerribetelement)
