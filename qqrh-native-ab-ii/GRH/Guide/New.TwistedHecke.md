# New.TwistedHecke

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## New.TwistedHecke.InterlacingCone

[Source](../../GRH/src/New/TwistedHecke/InterlacingCone.lean) · 136 lines in the indexed edition

```text
Part of: Dimension bounds mod p from flags and a cone volume (see New.TwistedHecke.Counting).

This file: Cyclic interlacing cone volume as a signed sum over permutations, via determinant of
indicators. The cyclic interlacing cone fills the share of one flag in volume.
```

**Imports**  [`Lib.General.LinearAlgebra.HaarUnique`](Lib.General.md#libgenerallinearalgebrahaarunique)

**Used by**  [`New.TwistedHecke.Counting`](New.TwistedHecke.md#newtwistedheckecounting)

## New.TwistedHecke.TwistingData

[Source](../../GRH/src/New/TwistedHecke/TwistingData.lean) · 148 lines in the indexed edition

```text
Part of: A Frobenius-twisted Hecke operator has small elementary divisors (see
New.Columns.TwistedHeckeType).

This file: Frobenius-twisted circle of letters: action, depth, excess, weight conditions, basic
properties.
```

**Imports**  [`Lib.General.Algebra.ZerosCostDegree`](Lib.General.md#libgeneralalgebrazeroscostdegree)

**Used by**  [`New.TwistedHecke.DeepFormCost`](New.TwistedHecke.md#newtwistedheckedeepformcost)

## New.TwistedHecke.DeepFormCost

[Source](../../GRH/src/New/TwistedHecke/DeepFormCost.lean) · 90 lines in the indexed edition

```text
Part of: Dimension bounds mod p from flags and a cone volume (see New.TwistedHecke.Counting).

This file: A form deep in every frame has a monomial of large cost.
```

**Imports**  [`New.TwistedHecke.TwistingData`](New.TwistedHecke.md#newtwistedhecketwistingdata)

**Used by**  [`New.TwistedHecke.ClassMeans`](New.TwistedHecke.md#newtwistedheckeclassmeans)

## New.TwistedHecke.ClassMeans

[Source](../../GRH/src/New/TwistedHecke/ClassMeans.lean) · 130 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

Part of: An approximate projector from averages over generic matrices (see
New.TwistedHecke.ElementaryDivisors).

This file: Integral conjugation-invariant means on generic Levi matrices splitting evaluation at 1
by weight.
```

**Imports**  [`New.TwistedHecke.DeepFormCost`](New.TwistedHecke.md#newtwistedheckedeepformcost)

**Used by**  [`New.TwistedHecke.RootLemma`](New.TwistedHecke.md#newtwistedheckerootlemma)

## New.TwistedHecke.RootLemma

[Source](../../GRH/src/New/TwistedHecke/RootLemma.lean) · 171 lines in the indexed edition

```text
A term least in all frames obeys Frobenius inequalities. When a Levi group acts on polynomials
in a circle of variable sets by Frobenius twists and inverse transposes in turn, a term least for
valuation plus a suitable weight among all translates has exponents obeying linear inequalities
(Stepanov's count of zeros against degree), which are used to bound the Hecke operator's divisors.
Twisted Dickson forms on Frobenius twists of symmetric powers, weight inequalities via the Lang map
and counts of zeros against degree are known. Related work: Ghate–Jana, Modular representations of
GL2(F_q) using calculus, 2025; Imai–Koskivirta, Automorphic vector bundles on the stack of G-zips,
2021; Bombieri, Counting points on curves over finite fields, Sém. Bourbaki 430, 1973.

General lemmas of commutative and general algebra (textbook or folklore).

This file: Root lemma: a term least in all frames obeys Frobenius inequalities; Gauss
filtrations.
```

**Imports**  [`New.TwistedHecke.ClassMeans`](New.TwistedHecke.md#newtwistedheckeclassmeans)

**Used by**  [`New.TwistedHecke.FrobeniusFactors`](New.TwistedHecke.md#newtwistedheckefrobeniusfactors)

## New.TwistedHecke.FrobeniusFactors

[Source](../../GRH/src/New/TwistedHecke/FrobeniusFactors.lean) · 134 lines in the indexed edition

```text
Part of: An approximate projector from averages over generic matrices (see
New.TwistedHecke.ElementaryDivisors).

This file: Frobenius-power products of generic matrices: monomial weights track the excess up to
error.
```

**Imports**  [`New.TwistedHecke.RootLemma`](New.TwistedHecke.md#newtwistedheckerootlemma)

**Used by**  [`New.TwistedHecke.Counting`](New.TwistedHecke.md#newtwistedheckecounting)

## New.TwistedHecke.Counting

[Source](../../GRH/src/New/TwistedHecke/Counting.lean) · 223 lines in the indexed edition

```text
Dimension bounds mod p from flags and a cone volume. For the elementary divisor bound, counting
flags against the volume of a cyclic interlacing cone shows that, mod p, forms whose exponents
nearly obey the Frobenius inequalities in all Levi frames fill at most about one part in the Hecke
operator's degree, and that forms its scaling makes divisible in all frames are rare. Volumes of
interlacing regions, Frobenius amplification and counting by leading terms along flags are known.
Related work: Forrester–Zhang, Corank-1 projections and the randomised Horn problem, 2021 (after
Dixon, 1905; Anderson, 1991); Bombieri, Counting points on curves over finite fields, Sém. Bourbaki
430, 1973; Okounkov, Brunn–Minkowski inequality for multiplicities, 1996.

This file: Flag count; amplification bounds dimension of conditioned forms by flags times lattice
points. Parahoric index times dim `TwistingData.excessCond` is at most (1+κ)m^N; size conditions.
Forms deep in all frames are rare: their mean depth is small.
```

**Imports**  [`New.TwistedHecke.InterlacingCone`](New.TwistedHecke.md#newtwistedheckeinterlacingcone), [`New.TwistedHecke.FrobeniusFactors`](New.TwistedHecke.md#newtwistedheckefrobeniusfactors), [`Lib.LocalGL.Green.CuspidalAtScalars`](Lib.LocalGL.md#liblocalglgreencuspidalatscalars)

**Used by**  [`New.TwistedHecke.ElementaryDivisors`](New.TwistedHecke.md#newtwistedheckeelementarydivisors)

## New.TwistedHecke.ElementaryDivisors

[Source](../../GRH/src/New/TwistedHecke/ElementaryDivisors.lean) · 248 lines in the indexed edition

```text
An approximate projector from averages over generic matrices. Conjugation-invariant linear forms
on polynomials in a generic Levi matrix split evaluation at the identity by weight, up to a
controlled power of p, and the resulting approximate projector onto forms nearly obeying the
Frobenius inequalities shows that the two halves of the Hecke operator pair almost perfectly. The
Schur algebra as dual of polynomials in a generic matrix, spanned by finite points in low degree,
and truncation by weights are known. Related work: Benson–Doty, Schur–Weyl duality over finite
fields, 2009; Green, Polynomial representations of GL_n, 1980; Donkin, On Schur algebras and related
algebras I, 1986.

Part of: A Frobenius-twisted Hecke operator has small elementary divisors (see
New.Columns.TwistedHeckeType).

This file: Twisted Hecke operator has small elementary divisors; approximate projector; Smith form
of ends.
```

**Imports**  [`New.Core.ModuleIndex`](New.Core.md#newcoremoduleindex), [`New.TwistedHecke.Counting`](New.TwistedHecke.md#newtwistedheckecounting)

**Used by**  [`New.Columns.TwistedHeckeType`](New.Columns.md#newcolumnstwistedhecketype)
