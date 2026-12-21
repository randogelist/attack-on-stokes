# Lib.ClassField

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## Lib.ClassField.GaloisCohomology.ContinuousCocycles

[Source](../../GRH/src/Lib/ClassField/GaloisCohomology/ContinuousCocycles.lean) · 60 lines in the indexed edition

```text
Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

This file: Continuous cocycles, coboundaries, H² and functoriality for discrete modules.
```

**Imports**  [`Lib.General.LinearAlgebra.Base`](Lib.General.md#libgenerallinearalgebrabase)

**Used by**  [`Lib.ClassField.GaloisCohomology.CyclicClass`](Lib.ClassField.md#libclassfieldgaloiscohomologycyclicclass)

## Lib.ClassField.Places.GaloisDefs

[Source](../../GRH/src/Lib/ClassField/Places/GaloisDefs.lean) · 133 lines in the indexed edition

```text
Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Profinite Galois groups, local fields, places, decomposition, inertia, Frobenius,
cyclotomic character.
```

**Imports**  [`Lib.General.LinearAlgebra.Base`](Lib.General.md#libgenerallinearalgebrabase)

**Used by**  [`Lib.ClassField.GaloisCohomology.CyclicClass`](Lib.ClassField.md#libclassfieldgaloiscohomologycyclicclass)

## Lib.ClassField.GaloisCohomology.CyclicClass

[Source](../../GRH/src/Lib/ClassField/GaloisCohomology/CyclicClass.lean) · 46 lines in the indexed edition

```text
Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

This file: Discrete Q/Z, continuous characters and the cyclic symbol δχ ∪ w.
```

**Imports**  [`Lib.ClassField.GaloisCohomology.ContinuousCocycles`](Lib.ClassField.md#libclassfieldgaloiscohomologycontinuouscocycles), [`Lib.ClassField.Places.GaloisDefs`](Lib.ClassField.md#libclassfieldplacesgaloisdefs)

**Used by**  [`Lib.ClassField.HeckeL.EulerProduct`](Lib.ClassField.md#libclassfieldheckeleulerproduct), [`Lib.ClassField.Places.LocalDefs`](Lib.ClassField.md#libclassfieldplaceslocaldefs)

## Lib.ClassField.HeckeL.EulerProduct

[Source](../../GRH/src/Lib/ClassField/HeckeL/EulerProduct.lean) · 278 lines in the indexed edition

```text
Part of: Hecke L-functions: Euler product, continuation to s = 1, non-vanishing, prime densities
(known result; see Lib.ClassField.HeckeL.HeckeContinuation).

Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes (known
result; see Lib.ClassField.Places.LocalFrobenius).

This file: Finite ideles: principal, local, S-ideles, openness, compactness, almost-everywhere
unramified characters. Euler products over primes of a number field, Dirichlet density, Dirichlet
series identity.
```

**Imports**  [`Lib.ClassField.GaloisCohomology.CyclicClass`](Lib.ClassField.md#libclassfieldgaloiscohomologycyclicclass), [`Lib.PadicHodge.Crystalline.NonUnitalUnits`](Lib.PadicHodge.md#libpadichodgecrystallinenonunitalunits), [`Lib.Adelic.Adeles.AdeleIdempotent`](Lib.Adelic.md#libadelicadelesadeleidempotent)

**Used by**  [`Lib.Adelic.Adeles.AdelicAbs`](Lib.Adelic.md#libadelicadelesadelicabs), [`Lib.General.Groups.ArtinDefs`](Lib.General.md#libgeneralgroupsartindefs), [`Lib.ClassField.HeckeCharacter.CharacterDefs`](Lib.ClassField.md#libclassfieldheckecharactercharacterdefs)

## Lib.ClassField.Places.LocalDefs

[Source](../../GRH/src/Lib/ClassField/Places/LocalDefs.lean) · 86 lines in the indexed edition

```text
Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

Part of: Local class field theory: invariant of the Brauer group, Artin map, norms, tame symbol
(known result; see Lib.ClassField.Local.ArtinMapAtPlace).

Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand quotient
(known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

This file: Definitions: uniformiser, order, cyclotomic character, local invariant, local Artin map,
chosen place.
```

**Imports**  [`Lib.ClassField.GaloisCohomology.CyclicClass`](Lib.ClassField.md#libclassfieldgaloiscohomologycyclicclass), [`Lib.General.Analysis.OstrowskiTaussky`](Lib.General.md#libgeneralanalysisostrowskitaussky)

**Used by**  [`Lib.ClassField.Places.ProfiniteGalois`](Lib.ClassField.md#libclassfieldplacesprofinitegalois), [`Lib.General.Groups.RatModInt`](Lib.General.md#libgeneralgroupsratmodint)

## Lib.ClassField.Places.ProfiniteGalois

[Source](../../GRH/src/Lib/ClassField/Places/ProfiniteGalois.lean) · 126 lines in the indexed edition

```text
Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Infinite Galois theory for an abstract profinite group: fixed fields, restriction,
continuity.
```

**Imports**  [`Lib.ClassField.Places.LocalDefs`](Lib.ClassField.md#libclassfieldplaceslocaldefs)

**Used by**  [`Lib.PadicHodge.PeriodRings.CpIntegers`](Lib.PadicHodge.md#libpadichodgeperiodringscpintegers), [`Lib.ClassField.Places.CyclotomicCharacter`](Lib.ClassField.md#libclassfieldplacescyclotomiccharacter), [`Lib.ClassField.GaloisCohomology.DiscreteUnits`](Lib.ClassField.md#libclassfieldgaloiscohomologydiscreteunits)

## Lib.ClassField.Places.CyclotomicCharacter

[Source](../../GRH/src/Lib/ClassField/Places/CyclotomicCharacter.lean) · 155 lines in the indexed edition

```text
Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Basic properties of decomposition groups, inertia groups and Frobenius elements.
Cyclotomic characters: values on Frobenius and inertia; continuity, surjectivity.
```

**Imports**  [`Lib.ClassField.Places.ProfiniteGalois`](Lib.ClassField.md#libclassfieldplacesprofinitegalois)

**Used by**  [`Lib.ClassField.Places.Places`](Lib.ClassField.md#libclassfieldplacesplaces), [`Lib.PadicHodge.PeriodRings.BdR`](Lib.PadicHodge.md#libpadichodgeperiodringsbdr), [`New.Data.Different`](New.Data.md#newdatadifferent), [`Lib.ClassField.GreenbergWiles.ExtendCharacter`](Lib.ClassField.md#libclassfieldgreenbergwilesextendcharacter)

## Lib.ClassField.Places.Places

[Source](../../GRH/src/Lib/ClassField/Places/Places.lean) · 147 lines in the indexed edition

```text
Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Places as valuation rings over primes: existence, conjugacy, finitely many ramified.
```

**Imports**  [`Lib.Adelic.Adeles.CoprimeValuation`](Lib.Adelic.md#libadelicadelescoprimevaluation), [`Lib.ClassField.Places.CyclotomicCharacter`](Lib.ClassField.md#libclassfieldplacescyclotomiccharacter)

**Used by**  [`Lib.ClassField.Places.LocalFrobenius`](Lib.ClassField.md#libclassfieldplaceslocalfrobenius)

## Lib.ClassField.Places.LocalFrobenius

[Source](../../GRH/src/Lib/ClassField/Places/LocalFrobenius.lean) · 97 lines in the indexed edition

```text
Known result: Hilbert ramification theory for infinite Galois extensions; ideles and ideal
classes. Here places are valuation rings of an algebraic closure acted on by an abstract profinite
group, and local fields are only henselian with finite residue field. Of tame inertia, only the
prime-to-p quotients and the relation with Frobenius are proved. Source: J. Neukirch, Algebraic
Number Theory, 1999, I §9, II §§7–9, VI §1; J.-P. Serre, Local Fields, 1979, I §7, IV §2; Stacks
Project, tag 09EE.

This file: Uniformisers and the normalised rational valuation on the algebraic closure of a local
field. Frobenius exists and, with inertia, topologically generates a local Galois group.
```

**Imports**  [`Lib.General.Groups.ArtinDefs`](Lib.General.md#libgeneralgroupsartindefs), [`Lib.ClassField.Places.Places`](Lib.ClassField.md#libclassfieldplacesplaces)

**Used by**  [`Lib.ClassField.Places.LocalExtension`](Lib.ClassField.md#libclassfieldplaceslocalextension)

## Lib.ClassField.Places.LocalExtension

[Source](../../GRH/src/Lib/ClassField/Places/LocalExtension.lean) · 53 lines in the indexed edition

```text
Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Finite extension of a local field is local, with ef equal to the degree.
```

**Imports**  [`Lib.ClassField.Places.LocalFrobenius`](Lib.ClassField.md#libclassfieldplaceslocalfrobenius)

**Used by**  [`Lib.ClassField.Places.UnramifiedCharacters`](Lib.ClassField.md#libclassfieldplacesunramifiedcharacters)

## Lib.ClassField.Places.UnramifiedCharacters

[Source](../../GRH/src/Lib/ClassField/Places/UnramifiedCharacters.lean) · 132 lines in the indexed edition

```text
Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Prime induced by a p-adic embedding; extension to the completion and finite adeles.
Unique unramified character with given value at Frobenius; uniform local constancy.
```

**Imports**  [`Lib.General.Algebra.AdicRingHomExt`](Lib.General.md#libgeneralalgebraadicringhomext), [`Lib.ClassField.Places.LocalExtension`](Lib.ClassField.md#libclassfieldplaceslocalextension)

**Used by**  [`Lib.ClassField.Places.PadicDecomposition`](Lib.ClassField.md#libclassfieldplacespadicdecomposition), [`Lib.CM.KroneckerLimit.LogTheta`](Lib.CM.md#libcmkroneckerlimitlogtheta), [`Lib.ClassField.GaloisCohomology.SylowReduction`](Lib.ClassField.md#libclassfieldgaloiscohomologysylowreduction), [`Lib.ClassField.HeckeCharacter.CharacterConjugates`](Lib.ClassField.md#libclassfieldheckecharactercharacterconjugates), [`Lib.GLn.SchurModule.WeightRepBasic`](Lib.GLn.md#libglnschurmoduleweightrepbasic)

## Lib.ClassField.Places.PadicDecomposition

[Source](../../GRH/src/Lib/ClassField/Places/PadicDecomposition.lean) · 134 lines in the indexed edition

```text
Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

Part of: Ax–Sen–Tate theorem and Tate's vanishing of the invariants of C_p(i) (known result; see
Lib.PadicHodge.TateSen.NearOne).

This file: Ax-Sen-Tate: fixed points in C_p are limits of fixed algebraic numbers. Decomposition
group identified with Galois group of the p-adic completion (Krasner).
```

**Imports**  [`Lib.PadicHodge.PeriodRings.CpIntegers`](Lib.PadicHodge.md#libpadichodgeperiodringscpintegers), [`Lib.ClassField.Places.UnramifiedCharacters`](Lib.ClassField.md#libclassfieldplacesunramifiedcharacters)

**Used by**  [`Lib.GaloisRep.Main.LocalEmbedding`](Lib.GaloisRep.md#libgaloisrepmainlocalembedding), [`Lib.ClassField.Places.FrobeniusOnRoots`](Lib.ClassField.md#libclassfieldplacesfrobeniusonroots)

## Lib.ClassField.HeckeCharacter.CharacterDefs

[Source](../../GRH/src/Lib/ClassField/HeckeCharacter/CharacterDefs.lean) · 56 lines in the indexed edition

```text
Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

This file: Unitary Hecke characters, characters of U(1), base change, weight and tame part.
```

**Imports**  [`Lib.ClassField.HeckeL.EulerProduct`](Lib.ClassField.md#libclassfieldheckeleulerproduct)

**Used by**  [`Lib.General.NumberTheory.UpsilonValues`](Lib.General.md#libgeneralnumbertheoryupsilonvalues), [`Lib.ClassField.HeckeCharacter.CharacterLevels`](Lib.ClassField.md#libclassfieldheckecharactercharacterlevels)

## Lib.ClassField.Places.AdeleNorm

[Source](../../GRH/src/Lib/ClassField/Places/AdeleNorm.lean) · 156 lines in the indexed edition

```text
General lemmas of algebraic number theory (textbook or folklore).

Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes (known
result; see Lib.ClassField.Places.LocalFrobenius).

Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus (known
result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Ideles to ideals and class group; large S; open subgroups that contain the principal
ideles of totally positive elements have finite index.
Dirichlet–Chevalley–Hasse S-unit theorem: finite generation and rank. Norm map on finite adeles of
an extension and its basic properties.
```

**Imports**  [`Lib.General.Groups.ArtinDefs`](Lib.General.md#libgeneralgroupsartindefs), [`Lib.Adelic.Adeles.IdeleHilbert90`](Lib.Adelic.md#libadelicadelesidelehilbert90), [`Lib.Adelic.Adeles.RationalPoints`](Lib.Adelic.md#libadelicadelesrationalpoints)

**Used by**  [`Lib.Adelic.Adeles.NormAbsValue`](Lib.Adelic.md#libadelicadelesnormabsvalue), [`Lib.ClassField.HeckeL.HeckeContinuation`](Lib.ClassField.md#libclassfieldheckelheckecontinuation), [`Lib.ClassField.Local.ArtinMapAtPlace`](Lib.ClassField.md#libclassfieldlocalartinmapatplace), [`Lib.ClassField.HeckeCharacter.CharacterLevels`](Lib.ClassField.md#libclassfieldheckecharactercharacterlevels), [`Lib.GaloisRep.BaseChange.BaseChangePlaces`](Lib.GaloisRep.md#libgaloisrepbasechangebasechangeplaces)

## Lib.ClassField.HeckeL.IdelicThetaSum

[Source](../../GRH/src/Lib/ClassField/HeckeL/IdelicThetaSum.lean) · 100 lines in the indexed edition

```text
Part of: Hecke L-functions: Euler product, continuation to s = 1, non-vanishing, prime densities
(known result; see Lib.ClassField.HeckeL.HeckeContinuation).

This file: Adelic theta sum of a tent; Riemann-sum estimate replacing Poisson summation.
```

**Imports**  [`Lib.Adelic.Adeles.AdelicModulus`](Lib.Adelic.md#libadelicadelesadelicmodulus)

**Used by**  [`Lib.ClassField.HeckeL.HeckeContinuation`](Lib.ClassField.md#libclassfieldheckelheckecontinuation)

## Lib.ClassField.HeckeL.HeckeContinuation

[Source](../../GRH/src/Lib/ClassField/HeckeL/HeckeContinuation.lean) · 181 lines in the indexed edition

```text
Known result: Euler product, continuation to s = 1, non-vanishing and prime densities for Hecke
L-functions. Only real s is treated, and a non-trivial character of integral angular type is
continued to a neighbourhood of 1 from Tate's integral by a Riemann sum instead of Poisson
summation. Non-vanishing is proved only when its square is non-trivial, and densities are over
primes of degree one, with bounded error. Source: J. Tate, Fourier analysis in number fields and
Hecke's zeta-functions, 1950, in Cassels–Fröhlich ch. XV, §4.4–4.5; J. Milne, Class Field Theory, VI
4.8–4.9 (finite order); S. Lang, Algebraic Number Theory, Part Three (Analytic Theory)
(non-vanishing); the Riemann-sum continuation is Müntz's formula over ℚ, Titchmarsh, Theory of the
Riemann zeta-function, §2.11.

This file: Hecke's theorem: L-function of a nontrivial Hecke character is analytic at 1.
```

**Imports**  [`Lib.General.Analysis.HolomorphicIntegral`](Lib.General.md#libgeneralanalysisholomorphicintegral), [`Lib.ClassField.Places.AdeleNorm`](Lib.ClassField.md#libclassfieldplacesadelenorm), [`Lib.ClassField.HeckeL.IdelicThetaSum`](Lib.ClassField.md#libclassfieldheckelidelicthetasum), [`Lib.Adelic.Adeles.MatrixApprox`](Lib.Adelic.md#libadelicadelesmatrixapprox)

**Used by**  [`Lib.ClassField.Global.AlbertBrauerHasseNoether`](Lib.ClassField.md#libclassfieldglobalalbertbrauerhassenoether), [`Lib.ClassField.HeckeL.AutCharLFunction`](Lib.ClassField.md#libclassfieldheckelautcharlfunction)

## Lib.ClassField.GaloisCohomology.DiscreteUnits

[Source](../../GRH/src/Lib/ClassField/GaloisCohomology/DiscreteUnits.lean) · 229 lines in the indexed edition

```text
Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

This file: Module over Z/l^r with small l-torsion admits primitive relation with prescribed zeros.
Discrete modules with continuous action, restriction, exact sequences, functions on finite sets.
Counting in exact sequences; left exactness of continuous 1-cocycles. Trivialised cocycles:
extension from orbit representatives, corestriction, submultiplicative count in exact sequences.
Additive notation for the multiplicative group of the algebraic closure.
```

**Imports**  [`Lib.General.Groups.RatModInt`](Lib.General.md#libgeneralgroupsratmodint), [`Lib.ClassField.Places.ProfiniteGalois`](Lib.ClassField.md#libclassfieldplacesprofinitegalois)

**Used by**  [`Lib.Adelic.Cartan.ProjectiveModules`](Lib.Adelic.md#libadeliccartanprojectivemodules), [`Lib.ClassField.GaloisCohomology.CupProduct`](Lib.ClassField.md#libclassfieldgaloiscohomologycupproduct)

## Lib.ClassField.GaloisCohomology.CupProduct

[Source](../../GRH/src/Lib/ClassField/GaloisCohomology/CupProduct.lean) · 83 lines in the indexed edition

```text
Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

Part of: Local Tate duality in degree 1, as an upper bound for orthogonal groups of cocycles (known
result; see Lib.ClassField.LocalDuality.CrystallineDuality).

This file: Cup product on cocycles, Cartier dual module, annihilators and their orders.
```

**Imports**  [`Lib.ClassField.GaloisCohomology.DiscreteUnits`](Lib.ClassField.md#libclassfieldgaloiscohomologydiscreteunits)

**Used by**  [`Lib.ClassField.GreenbergWiles.ExtendCharacter`](Lib.ClassField.md#libclassfieldgreenbergwilesextendcharacter), [`Lib.ClassField.GaloisCohomology.SylowReduction`](Lib.ClassField.md#libclassfieldgaloiscohomologysylowreduction)

## Lib.ClassField.GreenbergWiles.ExtendCharacter

[Source](../../GRH/src/Lib/ClassField/GreenbergWiles/ExtendCharacter.lean) · 124 lines in the indexed edition

```text
Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand quotient
(known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

This file: Herbrand-type index; counting equivariant maps from a lattice to a projective module.
Tate's index formula for the Herbrand quotient of a prime-order action.
```

**Imports**  [`Lib.ClassField.Places.CyclotomicCharacter`](Lib.ClassField.md#libclassfieldplacescyclotomiccharacter), [`Lib.ClassField.GaloisCohomology.CupProduct`](Lib.ClassField.md#libclassfieldgaloiscohomologycupproduct)

**Used by**  [`Lib.ClassField.GaloisCohomology.CyclicNorm`](Lib.ClassField.md#libclassfieldgaloiscohomologycyclicnorm), [`Lib.ClassField.HeckeCharacter.CharacterConjugates`](Lib.ClassField.md#libclassfieldheckecharactercharacterconjugates)

## Lib.ClassField.GaloisCohomology.SylowReduction

[Source](../../GRH/src/Lib/ClassField/GaloisCohomology/SylowReduction.lean) · 170 lines in the indexed edition

```text
Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

This file: Shapiro's lemma in degrees 0–2, corestriction, cor∘res = index, projection formula for
symbols. Hilbert 90 for continuous cocycles, Kummer cocycles, cup product as cyclic symbol. Sylow
reduction of H² statements to cyclic steps of prime degree.
```

**Imports**  [`Lib.ClassField.GaloisCohomology.CupProduct`](Lib.ClassField.md#libclassfieldgaloiscohomologycupproduct), [`Lib.ClassField.Places.UnramifiedCharacters`](Lib.ClassField.md#libclassfieldplacesunramifiedcharacters)

**Used by**  [`Lib.ClassField.GaloisCohomology.CyclicNorm`](Lib.ClassField.md#libclassfieldgaloiscohomologycyclicnorm), [`Lib.ClassField.Places.TameInertia`](Lib.ClassField.md#libclassfieldplacestameinertia)

## Lib.ClassField.GaloisCohomology.CyclicNorm

[Source](../../GRH/src/Lib/ClassField/GaloisCohomology/CyclicNorm.lean) · 155 lines in the indexed edition

```text
Known result: Galois cohomology in degrees ≤ 2, covering Shapiro, Hilbert 90, Kummer, symbols
and the Herbrand quotient. Only explicit continuous cocycles are used, and Shapiro's lemma appears
only as injectivity. Corestriction is summation on functions on a coset space, and Tate's lemma on
the Herbrand quotient is an index formula for a group of prime order. Source: J.-P. Serre, Galois
Cohomology (1997); Neukirch–Schmidt–Wingberg, Cohomology of Number Fields (2nd ed. 2008), Ch. I, VI;
Atiyah–Wall, Cohomology of groups, in Cassels–Fröhlich (1967), IV §8.

Part of: Local Tate duality in degree 1, as an upper bound for orthogonal groups of cocycles (known
result; see Lib.ClassField.LocalDuality.CrystallineDuality).

This file: Index of n-th powers in the multiplicative group of a local field. Tate's index formula
for norms on stable subgroups in prime-degree Galois extensions. Classes split by a cyclic extension
are symbols; symbols vanish exactly on norms.
```

**Imports**  [`Lib.ClassField.GreenbergWiles.ExtendCharacter`](Lib.ClassField.md#libclassfieldgreenbergwilesextendcharacter), [`Lib.ClassField.GaloisCohomology.SylowReduction`](Lib.ClassField.md#libclassfieldgaloiscohomologysylowreduction)

**Used by**  [`Lib.ClassField.LocalDuality.RealPlaceSymbols`](Lib.ClassField.md#libclassfieldlocaldualityrealplacesymbols)

## Lib.ClassField.Places.TameInertia

[Source](../../GRH/src/Lib/ClassField/Places/TameInertia.lean) · 103 lines in the indexed edition

```text
Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Structure of tame inertia: acts through roots of uniformiser, Frobenius acts by q.
```

**Imports**  [`Lib.ClassField.GaloisCohomology.SylowReduction`](Lib.ClassField.md#libclassfieldgaloiscohomologysylowreduction)

**Used by**  [`Lib.ClassField.LocalDuality.RealPlaceSymbols`](Lib.ClassField.md#libclassfieldlocaldualityrealplacesymbols), [`Lib.ClassField.Places.CyclotomicRamification`](Lib.ClassField.md#libclassfieldplacescyclotomicramification)

## Lib.ClassField.Places.FrobeniusOnRoots

[Source](../../GRH/src/Lib/ClassField/Places/FrobeniusOnRoots.lean) · 20 lines in the indexed edition

```text
Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Frobenius of Q_ℓ raises prime-to-ℓ roots of unity to powers of ℓ.
```

**Imports**  [`Lib.ClassField.Places.PadicDecomposition`](Lib.ClassField.md#libclassfieldplacespadicdecomposition)

**Used by**  [`Lib.ClassField.Places.DecompositionLocal`](Lib.ClassField.md#libclassfieldplacesdecompositionlocal), [`Lib.ClassField.Places.CyclotomicRamification`](Lib.ClassField.md#libclassfieldplacescyclotomicramification)

## Lib.ClassField.Places.DecompositionLocal

[Source](../../GRH/src/Lib/ClassField/Places/DecompositionLocal.lean) · 192 lines in the indexed edition

```text
Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Places from p-adic embeddings; decomposition group is Galois group of the completion.
Decomposition field is local; normalised valuation; index equals e·f in towers.
```

**Imports**  [`Lib.ClassField.Places.FrobeniusOnRoots`](Lib.ClassField.md#libclassfieldplacesfrobeniusonroots)

**Used by**  [`Lib.ClassField.LocalDuality.RealPlaceSymbols`](Lib.ClassField.md#libclassfieldlocaldualityrealplacesymbols), [`Lib.Cohomology.SmoothBaseChange.SmoothBaseChange`](Lib.Cohomology.md#libcohomologysmoothbasechangesmoothbasechange)

## Lib.ClassField.LocalDuality.RealPlaceSymbols

[Source](../../GRH/src/Lib/ClassField/LocalDuality/RealPlaceSymbols.lean) · 287 lines in the indexed edition

```text
Part of: Local Tate duality in degree 1, as an upper bound for orthogonal groups of cocycles
(known result; see Lib.ClassField.LocalDuality.CrystallineDuality).

Part of: Local class field theory: invariant of the Brauer group, Artin map, norms, tame symbol
(known result; see Lib.ClassField.Local.ArtinMapAtPlace).

This file: Invariant map Br(k) ≅ Q/Z of a henselian local field and its functoriality. Number of
Kummer cocycles; finiteness of local 1-cocycles of finite modules. The local Artin map sends
uniformisers to geometric Frobenius elements. Order bound for orthogonal cocycle groups, the
inequality for local Tate duality. Complex conjugations; symbol of a totally positive element dies
keeping real places real.
```

**Imports**  [`Lib.Adelic.Cartan.ProjectiveModules`](Lib.Adelic.md#libadeliccartanprojectivemodules), [`Lib.ClassField.GaloisCohomology.CyclicNorm`](Lib.ClassField.md#libclassfieldgaloiscohomologycyclicnorm), [`Lib.ClassField.Places.TameInertia`](Lib.ClassField.md#libclassfieldplacestameinertia), [`Lib.ClassField.Places.DecompositionLocal`](Lib.ClassField.md#libclassfieldplacesdecompositionlocal)

**Used by**  [`Lib.ClassField.Local.ArtinMapAtPlace`](Lib.ClassField.md#libclassfieldlocalartinmapatplace)

## Lib.ClassField.Local.ArtinMapAtPlace

[Source](../../GRH/src/Lib/ClassField/Local/ArtinMapAtPlace.lean) · 270 lines in the indexed edition

```text
Known result: Local class field theory, covering the invariant of the Brauer group, the Artin
map, norms and the tame symbol. It is proved here for henselian fields such as fixed fields of
decomposition groups, and the norm index in prime degree comes from Tate's lemma on the Herbrand
quotient. The Artin map sends uniformisers to geometric Frobenii. Source: J.-P. Serre, Local Fields
(1979), XII–XIV; J. S. Milne, Class Field Theory (v4.03), I and III 2.

This file: Local Artin map: norm functoriality, density, units to inertia, tame symbol, tame
generator.
```

**Imports**  [`Lib.ClassField.Places.AdeleNorm`](Lib.ClassField.md#libclassfieldplacesadelenorm), [`Lib.ClassField.LocalDuality.RealPlaceSymbols`](Lib.ClassField.md#libclassfieldlocaldualityrealplacesymbols)

**Used by**  [`Lib.ClassField.Global.AlbertBrauerHasseNoether`](Lib.ClassField.md#libclassfieldglobalalbertbrauerhassenoether), [`Lib.GaloisRep.LocalGlobal.TameExponent`](Lib.GaloisRep.md#libgaloisreplocalglobaltameexponent), [`Lib.ClassField.Places.SelmerDefs`](Lib.ClassField.md#libclassfieldplacesselmerdefs)

## Lib.ClassField.Global.AlbertBrauerHasseNoether

[Source](../../GRH/src/Lib/ClassField/Global/AlbertBrauerHasseNoether.lean) · 285 lines in the indexed edition

```text
Known result: Global class field theory, covering Albert–Brauer–Hasse–Noether, reciprocity,
existence and norms. Only finite ideles are used, real places are handled by total positivity, and
existence is proved only for totally complex fields. Reciprocity starts from cyclotomic characters
of prime conductor, and the auxiliary character is chosen by B. H. Neumann's covering lemma. Source:
J. S. Milne, Class Field Theory (v4.03, 2020), VI 4.9, VII 4–9, VIII 4; Tate, Global class field
theory, in Cassels–Fröhlich 1967, ch. VII; H. Hasse, Die Struktur der R. Brauerschen
Algebrenklassengruppe, Math. Ann. 107 (1933) (reciprocity from the sum formula).

Analytic second inequality for norm index; primes of degree one in every coset. Global Artin map as
product of local symbols: continuity, norm compatibility, splitting of places.
Albert–Brauer–Hasse–Noether: locally trivial Brauer classes vanish; Artin symbol kills norms.
```

**Imports**  [`Lib.Adelic.Adeles.NormAbsValue`](Lib.Adelic.md#libadelicadelesnormabsvalue), [`Lib.ClassField.HeckeL.HeckeContinuation`](Lib.ClassField.md#libclassfieldheckelheckecontinuation), [`Lib.ClassField.Local.ArtinMapAtPlace`](Lib.ClassField.md#libclassfieldlocalartinmapatplace)

**Used by**  [`Lib.ClassField.Global.ArtinReciprocity`](Lib.ClassField.md#libclassfieldglobalartinreciprocity)

## Lib.ClassField.Global.ArtinReciprocity

[Source](../../GRH/src/Lib/ClassField/Global/ArtinReciprocity.lean) · 138 lines in the indexed edition

```text
Part of: Global class field theory: Albert–Brauer–Hasse–Noether, reciprocity, existence, norms
(known result; see Lib.ClassField.Global.AlbertBrauerHasseNoether).

This file: Artin reciprocity law on principal finite ideles, via cyclotomic characters; sign law.
```

**Imports**  [`Lib.ClassField.Global.AlbertBrauerHasseNoether`](Lib.ClassField.md#libclassfieldglobalalbertbrauerhassenoether)

**Used by**  [`Lib.ClassField.Global.NormTheorems`](Lib.ClassField.md#libclassfieldglobalnormtheorems)

## Lib.ClassField.Global.NormTheorems

[Source](../../GRH/src/Lib/ClassField/Global/NormTheorems.lean) · 69 lines in the indexed edition

```text
Part of: Global class field theory: Albert–Brauer–Hasse–Noether, reciprocity, existence, norms
(known result; see Lib.ClassField.Global.AlbertBrauerHasseNoether).

This file: Surjectivity of Artin map, cyclic norm group, Hasse norm theorem for totally positive
elements.
```

**Imports**  [`Lib.ClassField.Global.ArtinReciprocity`](Lib.ClassField.md#libclassfieldglobalartinreciprocity)

**Used by**  [`Lib.ClassField.Global.CMNorms`](Lib.ClassField.md#libclassfieldglobalcmnorms), [`Lib.ClassField.Chebotarev.FrobeniusFilter`](Lib.ClassField.md#libclassfieldchebotarevfrobeniusfilter)

## Lib.ClassField.Global.CMNorms

[Source](../../GRH/src/Lib/ClassField/Global/CMNorms.lean) · 74 lines in the indexed edition

```text
Part of: Global class field theory: Albert–Brauer–Hasse–Noether, reciprocity, existence, norms
(known result; see Lib.ClassField.Global.AlbertBrauerHasseNoether).

This file: Class field theory of a CM extension: real ideles modulo norms, signs, splitting
character.
```

**Imports**  [`Lib.General.NumberTheory.UpsilonValues`](Lib.General.md#libgeneralnumbertheoryupsilonvalues), [`Lib.Adelic.Reduction.FirstMinimum`](Lib.Adelic.md#libadelicreductionfirstminimum), [`Lib.ClassField.Global.NormTheorems`](Lib.ClassField.md#libclassfieldglobalnormtheorems)

**Used by**  [`Lib.ClassField.HeckeCharacter.SplittingCharExists`](Lib.ClassField.md#libclassfieldheckecharactersplittingcharexists), [`Lib.Adelic.Landherr.SumOfTwoSquares`](Lib.Adelic.md#libadeliclandherrsumoftwosquares), [`Lib.LocalGL.TraceFormula.ChangingSigns`](Lib.LocalGL.md#liblocalgltraceformulachangingsigns)

## Lib.ClassField.HeckeCharacter.SplittingCharExists

[Source](../../GRH/src/Lib/ClassField/HeckeCharacter/SplittingCharExists.lean) · 36 lines in the indexed edition

```text
Known result: Algebraic Hecke characters (type A₀) and the extension of the quadratic character
of a CM field. The result is stated here for tamely ramified characters of the norm-one torus of a
CM field. The extension of the quadratic character is everywhere unramified of weight one, which
holds for the fields used here and not in general. Source: A. Weil, On a certain type of characters
of the idèle-class group of an algebraic number-field, Tokyo–Nikko symposium 1955 (1956); exposition
A. Raghuram, Notes on the arithmetic of Hecke L-functions, arXiv:2207.03399, §4.

This file: Existence of an unramified splitting Hecke character of a CM field.
```

**Imports**  [`Lib.ClassField.Global.CMNorms`](Lib.ClassField.md#libclassfieldglobalcmnorms)

**Used by**  [`New.Data.WeilDataOfE`](New.Data.md#newdataweildataofe)

## Lib.ClassField.HeckeCharacter.CharacterLevels

[Source](../../GRH/src/Lib/ClassField/HeckeCharacter/CharacterLevels.lean) · 56 lines in the indexed edition

```text
Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

This file: Rational and tame-level points of U(1); finiteness of its ray class group.
```

**Imports**  [`Lib.ClassField.Places.AdeleNorm`](Lib.ClassField.md#libclassfieldplacesadelenorm), [`Lib.ClassField.HeckeCharacter.CharacterDefs`](Lib.ClassField.md#libclassfieldheckecharactercharacterdefs)

**Used by**  [`Lib.ClassField.HeckeCharacter.CharacterConjugates`](Lib.ClassField.md#libclassfieldheckecharactercharacterconjugates), [`Lib.ClassField.Places.SelmerDefs`](Lib.ClassField.md#libclassfieldplacesselmerdefs)

## Lib.ClassField.HeckeCharacter.CharacterConjugates

[Source](../../GRH/src/Lib/ClassField/HeckeCharacter/CharacterConjugates.lean) · 149 lines in the indexed edition

```text
Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

This file: Existence, finiteness and algebraicity of tame algebraic characters of the norm-one
torus. p-adic absolute value of an algebraic Hecke character is given by its weights. Conjugates of
algebraic characters: modulus one, permuted weight, conjugated tame part.
```

**Imports**  [`Lib.ClassField.GreenbergWiles.ExtendCharacter`](Lib.ClassField.md#libclassfieldgreenbergwilesextendcharacter), [`Lib.ClassField.Places.UnramifiedCharacters`](Lib.ClassField.md#libclassfieldplacesunramifiedcharacters), [`Lib.ClassField.HeckeCharacter.CharacterLevels`](Lib.ClassField.md#libclassfieldheckecharactercharacterlevels)

**Used by**  [`Lib.ClassField.HeckeCharacter.SplittingCharOnU1`](Lib.ClassField.md#libclassfieldheckecharactersplittingcharonu1)

## Lib.ClassField.HeckeCharacter.SplittingCharOnU1

[Source](../../GRH/src/Lib/ClassField/HeckeCharacter/SplittingCharOnU1.lean) · 78 lines in the indexed edition

```text
Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

This file: Local values of base change; weight, powers and algebraicity of the splitting
character.
```

**Imports**  [`Lib.ClassField.HeckeCharacter.CharacterConjugates`](Lib.ClassField.md#libclassfieldheckecharactercharacterconjugates), [`Lib.Weil.Construction.PairDefs`](Lib.Weil.md#libweilconstructionpairdefs)

**Used by**  [`Lib.ClassField.HeckeL.AutCharLFunction`](Lib.ClassField.md#libclassfieldheckelautcharlfunction), [`New.Seesaw.IntegralAway`](New.Seesaw.md#newseesawintegralaway)

## Lib.ClassField.HeckeL.AutCharLFunction

[Source](../../GRH/src/Lib/ClassField/HeckeL/AutCharLFunction.lean) · 85 lines in the indexed edition

```text
Part of: Hecke L-functions: Euler product, continuation to s = 1, non-vanishing, prime densities
(known result; see Lib.ClassField.HeckeL.HeckeContinuation).

Part of: ℓ-adic avatar of an algebraic Hecke character and its local behaviour (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM field
(known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

This file: L-function of a base-changed U(1) character: type, symmetry, non-vanishing for s ≥ 1.
```

**Imports**  [`Lib.ClassField.HeckeL.HeckeContinuation`](Lib.ClassField.md#libclassfieldheckelheckecontinuation), [`Lib.ClassField.HeckeCharacter.SplittingCharOnU1`](Lib.ClassField.md#libclassfieldheckecharactersplittingcharonu1)

**Used by**  [`New.Curve.PeriodDefs`](New.Curve.md#newcurveperioddefs), [`Lib.Weil.Unramified.UniformiserScalar`](Lib.Weil.md#libweilunramifieduniformiserscalar), [`Lib.ClassField.HeckeCharacter.LineParabolic`](Lib.ClassField.md#libclassfieldheckecharacterlineparabolic), [`Lib.PadicHodge.Characters.LocalCharacters`](Lib.PadicHodge.md#libpadichodgecharacterslocalcharacters)

## Lib.ClassField.HeckeCharacter.LineParabolic

[Source](../../GRH/src/Lib/ClassField/HeckeCharacter/LineParabolic.lean) · 177 lines in the indexed edition

```text
Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: Tamely ramified characters, local components and residues; data and theta integrals
named. Equivariant maps from local data to automorphic functions; real sign classes. Coordinates on
radical and Levi factor of an isotropic line stabiliser.
```

**Imports**  [`Lib.Adelic.Adeles.ExtensionByZero`](Lib.Adelic.md#libadelicadelesextensionbyzero), [`Lib.Weil.GaussSum.ShearInvariance`](Lib.Weil.md#libweilgausssumshearinvariance), [`Lib.ClassField.HeckeL.AutCharLFunction`](Lib.ClassField.md#libclassfieldheckelautcharlfunction), [`Lib.Adelic.CuspForms.Petersson`](Lib.Adelic.md#libadeliccuspformspetersson), [`Lib.SiegelWeil.SingularForms.AdaptedHom`](Lib.SiegelWeil.md#libsiegelweilsingularformsadaptedhom)

**Used by**  [`Lib.ClassField.HeckeCharacter.CharOfDet`](Lib.ClassField.md#libclassfieldheckecharactercharofdet)

## Lib.ClassField.HeckeCharacter.CharOfDet

[Source](../../GRH/src/Lib/ClassField/HeckeCharacter/CharOfDet.lean) · 21 lines in the indexed edition

```text
Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

This file: Tame Hecke character on determinants of integral adelic points is product of residue
characters.
```

**Imports**  [`Lib.Weil.DualPair.PairReal`](Lib.Weil.md#libweildualpairpairreal), [`Lib.ClassField.HeckeCharacter.LineParabolic`](Lib.ClassField.md#libclassfieldheckecharacterlineparabolic)

**Used by**  [`Lib.ClassField.HeckeCharacter.LocalCharacters`](Lib.ClassField.md#libclassfieldheckecharacterlocalcharacters)

## Lib.ClassField.HeckeCharacter.LocalCharacters

[Source](../../GRH/src/Lib/ClassField/HeckeCharacter/LocalCharacters.lean) · 35 lines in the indexed edition

```text
Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

This file: Global characters of the determinant read through local components at chosen places.
```

**Imports**  [`Lib.ClassField.HeckeCharacter.CharOfDet`](Lib.ClassField.md#libclassfieldheckecharactercharofdet)

**Used by**  [`Lib.Weil.DualPair.TwoLineTerms`](Lib.Weil.md#libweildualpairtwolineterms)

## Lib.ClassField.HeckeCharacter.LevelModulus

[Source](../../GRH/src/Lib/ClassField/HeckeCharacter/LevelModulus.lean) · 152 lines in the indexed edition

```text
Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

Part of: Contravariant form on Weyl's lattice, Fischer product, irreducibility under U(n) (known
result; see Lib.Adelic.CuspForms.DeltaForms).

This file: Surjective reduction of the level group; tame characters modulo a modulus. Polarisation
of determinant powers through the Fischer pairing, from unitary to all matrices. The modulus M^c Q
built from the chosen places and its support.
```

**Imports**  [`Lib.Adelic.CuspForms.LevelForms`](Lib.Adelic.md#libadeliccuspformslevelforms), [`Lib.Weil.CompactLift.BranchingPeriod`](Lib.Weil.md#libweilcompactliftbranchingperiod), [`Lib.Weil.DualPair.ModularDataDecay`](Lib.Weil.md#libweildualpairmodulardatadecay), [`Lib.Weil.DualPair.ThetaIntegralLaws`](Lib.Weil.md#libweildualpairthetaintegrallaws)

**Used by**  [`Lib.Weil.Lift.Staircase`](Lib.Weil.md#libweilliftstaircase), [`New.Rows.StackedDeterminants`](New.Rows.md#newrowsstackeddeterminants), [`New.Exchange.ExchangeTheorem`](New.Exchange.md#newexchangeexchangetheorem), [`Lib.Adelic.Hecke.ClassSumBounds`](Lib.Adelic.md#libadelicheckeclasssumbounds)

## Lib.ClassField.Chebotarev.FrobeniusFilter

[Source](../../GRH/src/Lib/ClassField/Chebotarev/FrobeniusFilter.lean) · 73 lines in the indexed edition

```text
Known result: Chebotarev's density theorem, existence form. Only existence is proved, namely
that Frobenius elements at primes of degree one outside a finite set are dense in the absolute
Galois group. No density value is given. Source: J. S. Milne, Class Field Theory, VIII 7.4
(Deuring's reduction); Stevenhagen–Lenstra, Chebotarëv and his density theorem, Math. Intelligencer
18 (1996).

Part of: Galois representations attached to forms on definite unitary groups (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

This file: Chebotarev, existence form: Frobenius elements at degree-one primes are dense. Filter of
most degree-one Frobenius elements; density and properness from Chebotarev.
```

**Imports**  [`Lib.GaloisRep.Pseudocharacter.FibreSum`](Lib.GaloisRep.md#libgaloisreppseudocharacterfibresum), [`Lib.ClassField.Global.NormTheorems`](Lib.ClassField.md#libclassfieldglobalnormtheorems)

**Used by**  [`Lib.ClassField.Global.Avatars`](Lib.ClassField.md#libclassfieldglobalavatars), [`Lib.GaloisRep.Main.AttachedDefs`](Lib.GaloisRep.md#libgaloisrepmainattacheddefs)

## Lib.ClassField.Global.Avatars

[Source](../../GRH/src/Lib/ClassField/Global/Avatars.lean) · 263 lines in the indexed edition

```text
Part of: Global class field theory: Albert–Brauer–Hasse–Noether, reciprocity, existence, norms
(known result; see Lib.ClassField.Global.AlbertBrauerHasseNoether).

This file: Existence theorem of class field theory for totally complex fields, by Kummer counting.
p-adic avatar of algebraic Hecke characters over totally complex fields; values off p.
```

**Imports**  [`Lib.ClassField.Chebotarev.FrobeniusFilter`](Lib.ClassField.md#libclassfieldchebotarevfrobeniusfilter)

**Used by**  [`Lib.GaloisRep.BaseChange.UnitaryRoots`](Lib.GaloisRep.md#libgaloisrepbasechangeunitaryroots), [`Lib.PadicHodge.Characters.LocalCharacters`](Lib.PadicHodge.md#libpadichodgecharacterslocalcharacters), [`Lib.ClassField.Places.Conjugation`](Lib.ClassField.md#libclassfieldplacesconjugation), [`Lib.ClassField.GreenbergWiles.SelmerBasic`](Lib.ClassField.md#libclassfieldgreenbergwilesselmerbasic)

## Lib.ClassField.Places.SelmerDefs

[Source](../../GRH/src/Lib/ClassField/Places/SelmerDefs.lean) · 90 lines in the indexed edition

```text
Part of: Bound for the odd part of a twisted Tate–Shafarevich group of an abelian CM field
(known result; see Lib.Cyclotomic.OddSha.OddShaBound).

Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes (known
result; see Lib.ClassField.Places.LocalFrobenius).

This file: Complex conjugation, anticyclotomic characters, Selmer cocycles, Tate twists, odd Sha:
definitions.
```

**Imports**  [`Lib.Adelic.Adeles.LocalComponents`](Lib.Adelic.md#libadelicadeleslocalcomponents), [`Lib.General.NumberTheory.StableLattice`](Lib.General.md#libgeneralnumbertheorystablelattice), [`Lib.ClassField.HeckeCharacter.CharacterLevels`](Lib.ClassField.md#libclassfieldheckecharactercharacterlevels), [`Lib.ClassField.Local.ArtinMapAtPlace`](Lib.ClassField.md#libclassfieldlocalartinmapatplace)

**Used by**  [`Lib.General.NumberTheory.Valuation`](Lib.General.md#libgeneralnumbertheoryvaluation), [`Lib.ClassField.Places.Conjugation`](Lib.ClassField.md#libclassfieldplacesconjugation), [`New.Selmer.BlocksAndCocycles`](New.Selmer.md#newselmerblocksandcocycles)

## Lib.ClassField.Places.CyclotomicRamification

[Source](../../GRH/src/Lib/ClassField/Places/CyclotomicRamification.lean) · 26 lines in the indexed edition

```text
Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Cyclotomic p-power tower of Q_p is totally ramified; inertia hits each cyclotomic
value.
```

**Imports**  [`Lib.ClassField.Places.FrobeniusOnRoots`](Lib.ClassField.md#libclassfieldplacesfrobeniusonroots), [`Lib.ClassField.Places.TameInertia`](Lib.ClassField.md#libclassfieldplacestameinertia)

**Used by**  [`Lib.PadicHodge.TateSen.NearOne`](Lib.PadicHodge.md#libpadichodgetatesennearone)

## Lib.ClassField.Places.Conjugation

[Source](../../GRH/src/Lib/ClassField/Places/Conjugation.lean) · 88 lines in the indexed edition

```text
Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM field
(known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

This file: Complex conjugation on Galois group, places, Frobenius, inertia; anticyclotomic
characters locally.
```

**Imports**  [`Lib.ClassField.Places.SelmerDefs`](Lib.ClassField.md#libclassfieldplacesselmerdefs), [`Lib.ClassField.Global.Avatars`](Lib.ClassField.md#libclassfieldglobalavatars)

**Used by**  [`Lib.ClassField.Grunwald.Grunwald`](Lib.ClassField.md#libclassfieldgrunwaldgrunwald), [`Lib.Cyclotomic.Kolyvagin.Components`](Lib.Cyclotomic.md#libcyclotomickolyvagincomponents)

## Lib.ClassField.Grunwald.Grunwald

[Source](../../GRH/src/Lib/ClassField/Grunwald/Grunwald.lean) · 60 lines in the indexed edition

```text
Part of: Grunwald–Wang theorem in prime exponent (known result; see
Lib.GaloisRep.Main.AttachedDeterminant).

This file: Grunwald's theorem in prime exponent over a totally complex field; symmetrised
characters.
```

**Imports**  [`Lib.GaloisRep.WeightCongruence.WeightCongruence`](Lib.GaloisRep.md#libgaloisrepweightcongruenceweightcongruence), [`Lib.ClassField.Places.Conjugation`](Lib.ClassField.md#libclassfieldplacesconjugation)

**Used by**  [`Lib.GaloisRep.Main.AttachedDeterminant`](Lib.GaloisRep.md#libgaloisrepmainattacheddeterminant)

## Lib.ClassField.Places.LocalBasics

[Source](../../GRH/src/Lib/ClassField/Places/LocalBasics.lean) · 26 lines in the indexed edition

```text
Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Principal units, places above q, primes 1 mod m split in cyclotomic fields.
```

**Imports**  [`Lib.Cyclotomic.Voronoi.StickelbergerInteger`](Lib.Cyclotomic.md#libcyclotomicvoronoistickelbergerinteger), [`Lib.Cyclotomic.Kolyvagin.Components`](Lib.Cyclotomic.md#libcyclotomickolyvagincomponents)

**Used by**  [`Lib.Cyclotomic.Stickelberger.GaussSums`](Lib.Cyclotomic.md#libcyclotomicstickelbergergausssums)

## Lib.ClassField.GreenbergWiles.SelmerBasic

[Source](../../GRH/src/Lib/ClassField/GreenbergWiles/SelmerBasic.lean) · 153 lines in the indexed edition

```text
Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

This file: Selmer cocycle groups, their finiteness, S-units, split primes, tame generators,
places.
```

**Imports**  [`Lib.ClassField.Global.Avatars`](Lib.ClassField.md#libclassfieldglobalavatars)

**Used by**  [`Lib.ClassField.GreenbergWiles.EquivariantUnits`](Lib.ClassField.md#libclassfieldgreenbergwilesequivariantunits)

## Lib.ClassField.GreenbergWiles.EquivariantUnits

[Source](../../GRH/src/Lib/ClassField/GreenbergWiles/EquivariantUnits.lean) · 73 lines in the indexed edition

```text
General lemmas of algebraic number theory (textbook or folklore).

Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes (known
result; see Lib.ClassField.Places.LocalFrobenius).

This file: Herbrand's equivariant S-unit theorem: units plus Z span permutation module of places.
```

**Imports**  [`Lib.ClassField.GreenbergWiles.SelmerBasic`](Lib.ClassField.md#libclassfieldgreenbergwilesselmerbasic)

**Used by**  [`Lib.ClassField.GreenbergWiles.SplitPrimeReciprocity`](Lib.ClassField.md#libclassfieldgreenbergwilessplitprimereciprocity)

## Lib.ClassField.GreenbergWiles.SplitPrimeReciprocity

[Source](../../GRH/src/Lib/ClassField/GreenbergWiles/SplitPrimeReciprocity.lean) · 120 lines in the indexed edition

```text
Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

This file: Power residue symbols of S-units give exactly the relations on tame ramification of
cocycles.
```

**Imports**  [`Lib.ClassField.GreenbergWiles.EquivariantUnits`](Lib.ClassField.md#libclassfieldgreenbergwilesequivariantunits)

**Used by**  [`Lib.ClassField.GreenbergWiles.ProjectiveCount`](Lib.ClassField.md#libclassfieldgreenbergwilesprojectivecount)

## Lib.ClassField.GreenbergWiles.ProjectiveCount

[Source](../../GRH/src/Lib/ClassField/GreenbergWiles/ProjectiveCount.lean) · 77 lines in the indexed edition

```text
Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

This file: Count of trivialised cocycles for a projective module (Euler characteristic type
formula).
```

**Imports**  [`Lib.ClassField.GreenbergWiles.SplitPrimeReciprocity`](Lib.ClassField.md#libclassfieldgreenbergwilessplitprimereciprocity)

**Used by**  [`Lib.ClassField.GreenbergWiles.GreenbergWilesBound`](Lib.ClassField.md#libclassfieldgreenbergwilesgreenbergwilesbound)

## Lib.ClassField.GreenbergWiles.GreenbergWilesBound

[Source](../../GRH/src/Lib/ClassField/GreenbergWiles/GreenbergWilesBound.lean) · 64 lines in the indexed edition

```text
Known result: Greenberg–Wiles formula, as a lower bound for the dual side. Only this lower bound
is proved, under a hypothesis of a central element acting without fixed vectors. The dual Selmer
group is replaced by relations among values on tame inertia at auxiliary split primes, and no local
duality is used. Source: H. Darmon, F. Diamond, R. Taylor, Fermat's Last Theorem (1995; 2007 text),
Thm 2.18–2.19; A. Wiles, Ann. of Math. 141 (1995), Prop. 1.6; J. S. Milne, Arithmetic Duality
Theorems, I 4.10, 5.1; L. Washington, Galois cohomology (1997), Thm 2.

This file: Bound on trivialised cocycles when a central element acts without fixed vectors.
```

**Imports**  [`Lib.ClassField.GreenbergWiles.ProjectiveCount`](Lib.ClassField.md#libclassfieldgreenbergwilesprojectivecount)

**Used by**  [`Lib.ClassField.GreenbergWiles.SelmerRelations`](Lib.ClassField.md#libclassfieldgreenbergwilesselmerrelations)

## Lib.ClassField.GreenbergWiles.SelmerRelations

[Source](../../GRH/src/Lib/ClassField/GreenbergWiles/SelmerRelations.lean) · 137 lines in the indexed edition

```text
Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

This file: Selmer conditions against trivialisations; many relations at split primes:
Greenberg–Wiles lower bound.
```

**Imports**  [`Lib.ClassField.GreenbergWiles.GreenbergWilesBound`](Lib.ClassField.md#libclassfieldgreenbergwilesgreenbergwilesbound)

**Used by**  [`Lib.ClassField.GreenbergWiles.SelmerMembership`](Lib.ClassField.md#libclassfieldgreenbergwilesselmermembership)

## Lib.ClassField.GreenbergWiles.SelmerMembership

[Source](../../GRH/src/Lib/ClassField/GreenbergWiles/SelmerMembership.lean) · 19 lines in the indexed edition

```text
Part of: Greenberg–Wiles formula, as a lower bound for the dual side (known result; see
Lib.ClassField.GreenbergWiles.GreenbergWilesBound).

Set-up used by: Greenberg–Wiles formula, as a lower bound for the dual side.

This file: Membership in Selmer groups of cocycles; dropping conditions and places where
unramified.
```

**Imports**  [`Lib.Cyclotomic.Stickelberger.GaussSums`](Lib.Cyclotomic.md#libcyclotomicstickelbergergausssums), [`Lib.ClassField.GreenbergWiles.SelmerRelations`](Lib.ClassField.md#libclassfieldgreenbergwilesselmerrelations)

**Used by**  [`Lib.ClassField.GaloisCohomology.TameCocycles`](Lib.ClassField.md#libclassfieldgaloiscohomologytamecocycles)

## Lib.ClassField.GaloisCohomology.TameCocycles

[Source](../../GRH/src/Lib/ClassField/GaloisCohomology/TameCocycles.lean) · 75 lines in the indexed edition

```text
Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

Part of: Local Tate duality in degree 1, as an upper bound for orthogonal groups of cocycles (known
result; see Lib.ClassField.LocalDuality.CrystallineDuality).

Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes (known
result; see Lib.ClassField.Places.LocalFrobenius).

This file: Tame cocycles are determined by a tame generator and Frobenius; local length bound.
```

**Imports**  [`Lib.ClassField.GreenbergWiles.SelmerMembership`](Lib.ClassField.md#libclassfieldgreenbergwilesselmermembership)

**Used by**  [`New.Selmer.Corepresentable`](New.Selmer.md#newselmercorepresentable), [`Lib.Cyclotomic.Kolyvagin.ComponentBound`](Lib.Cyclotomic.md#libcyclotomickolyvagincomponentbound)

## Lib.ClassField.LocalDuality.CrystallineDuality

[Source](../../GRH/src/Lib/ClassField/LocalDuality/CrystallineDuality.lean) · 124 lines in the indexed edition

```text
Known result: Local Tate duality in degree 1, as an upper bound for orthogonal groups of
cocycles. Only the inequality is proved, not perfectness or the Euler characteristic formula. It is
proved outright when Galois acts through a p-group (Kummer theory, dévissage), and otherwise it
descends by a Sylow argument from a largest orthogonal pair, supplied by crystalline cocycles of a
twist. Source: J.-P. Serre, Galois Cohomology (1997), II §5.2 Thm 2 and §5.7; J. S. Milne,
Arithmetic Duality Theorems (2nd ed. 2006), I 2.3, 2.8.

This file: Dual crystalline lattices have complementary cocycle counts; index form of the local
duality inequality.
```

**Imports**  [`Lib.PadicHodge.BlochKato.BlochKato`](Lib.PadicHodge.md#libpadichodgeblochkatoblochkato), [`Lib.CM.FormalGroup.FormalHeight`](Lib.CM.md#libcmformalgroupformalheight), [`Lib.Weil.Construction.FockThetaFunctions`](Lib.Weil.md#libweilconstructionfockthetafunctions)

**Used by**  [`New.Selmer.CrystallineRank`](New.Selmer.md#newselmercrystallinerank)
