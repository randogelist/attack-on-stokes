# Lib.GaloisRep

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## Lib.GaloisRep.Hilbert90.TameDescent

[Source](../../GRH/src/Lib/GaloisRep/Hilbert90/TameDescent.lean) · 180 lines in the indexed edition

```text
Known result: Hilbert 90 for GL_n and norm surjectivity on units, for a cyclic action at
congruence level. The results are stated over Artinian, finite or profinite rings, and also for
finite ideles. The action need only be free away from an invariant element m and have an element of
trace one modulo m, and the cocycles, coboundaries and units are congruent to 1 modulo m. Source: A.
Speiser 1919; J.-P. Serre, Corps locaux, 1962, Ch. X §1 Prop. 3 and Ch. V §2; S. Chase, D. Harrison,
A. Rosenberg, Galois theory and Galois cohomology of commutative rings, Mem. AMS 52, 1965; for the
norm on O[γ], P. Scholze, The Langlands-Kottwitz approach for some simple Shimura varieties, 2013,
Lemma 2.2.
```

**Imports**  [`Lib.General.LinearAlgebra.ValuedMatrix`](Lib.General.md#libgenerallinearalgebravaluedmatrix), [`Lib.Adelic.Adeles.AdeleIdempotent`](Lib.Adelic.md#libadelicadelesadeleidempotent)

**Used by**  [`Lib.GaloisRep.Hilbert90.UnitaryHilbert90`](Lib.GaloisRep.md#libgaloisrephilbert90unitaryhilbert90), [`Lib.Adelic.Adeles.IdeleHilbert90`](Lib.Adelic.md#libadelicadelesidelehilbert90)

## Lib.GaloisRep.Hilbert90.UnitaryHilbert90

[Source](../../GRH/src/Lib/GaloisRep/Hilbert90/UnitaryHilbert90.lean) · 93 lines in the indexed edition

```text
Part of: Hilbert 90 for GL_n and norm surjectivity on units, cyclic action, congruence level
(known result; see Lib.GaloisRep.Hilbert90.TameDescent).

This file: Unitary Hilbert 90 at level m and orthonormal frames over profinite rings.
```

**Imports**  [`Lib.GaloisRep.Hilbert90.TameDescent`](Lib.GaloisRep.md#libgaloisrephilbert90tamedescent)

**Used by**  [`Lib.Adelic.Witt.SpaceOperations`](Lib.Adelic.md#libadelicwittspaceoperations), [`Lib.GaloisRep.BaseChange.OrbitClassSum`](Lib.GaloisRep.md#libgaloisrepbasechangeorbitclasssum)

## Lib.GaloisRep.Main.LocalEmbedding

[Source](../../GRH/src/Lib/GaloisRep/Main/LocalEmbedding.lean) · 74 lines in the indexed edition

```text
Part of: Galois representations attached to forms on definite unitary groups (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

This file: Local conditions: unramified or crystalline, finite type, killing polynomials, jumps.
Decomposition group versus local Galois group: Frobenius, inertia, cyclotomic character agree.
```

**Imports**  [`Lib.ClassField.Places.PadicDecomposition`](Lib.ClassField.md#libclassfieldplacespadicdecomposition), [`Lib.PadicHodge.Crystalline.Defs`](Lib.PadicHodge.md#libpadichodgecrystallinedefs), [`Lib.Weil.Unramified.SphericalHecke`](Lib.Weil.md#libweilunramifiedsphericalhecke)

**Used by**  [`Lib.CM.Genus.QuadraticZeta`](Lib.CM.md#libcmgenusquadraticzeta), [`Lib.PadicHodge.WachKisin.KummerChartExists`](Lib.PadicHodge.md#libpadichodgewachkisinkummerchartexists), [`Lib.GaloisRep.Main.AttachedDefs`](Lib.GaloisRep.md#libgaloisrepmainattacheddefs)

## Lib.GaloisRep.BaseChange.OrbitClassSum

[Source](../../GRH/src/Lib/GaloisRep/BaseChange/OrbitClassSum.lean) · 131 lines in the indexed edition

```text
Auxiliary definitions and lemmas for base change (norm roots, matching pairs and cocycle
splitting for unitary matrices, a CM-field lemma), plus one general group-action lemma on class sums
of orbit counts.

Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local matching)
(known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

This file: Polynomial roots inverting the norm, matched pairs of test functions, splitting of
cocycles. Matching of unit functions at a principal tame level. Units with invertible skew part.
Class sum of orbit counts equals the mass of the stabiliser's classes.
```

**Imports**  [`Lib.Adelic.Hecke.ClassMean`](Lib.Adelic.md#libadelicheckeclassmean), [`Lib.GaloisRep.Hilbert90.UnitaryHilbert90`](Lib.GaloisRep.md#libgaloisrephilbert90unitaryhilbert90), [`Lib.Adelic.Adeles.LocalComponents`](Lib.Adelic.md#libadelicadeleslocalcomponents)

**Used by**  [`Lib.Adelic.Reduction.MinkowskiSecond`](Lib.Adelic.md#libadelicreductionminkowskisecond), [`Lib.GaloisRep.BaseChange.BaseChangePlaces`](Lib.GaloisRep.md#libgaloisrepbasechangebasechangeplaces)

## Lib.GaloisRep.BaseChange.BaseChangePlaces

[Source](../../GRH/src/Lib/GaloisRep/BaseChange/BaseChangePlaces.lean) · 153 lines in the indexed edition

```text
General lemmas of algebraic number theory (textbook or folklore).

Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local matching)
(known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

This file: A totally complex number field with a conjugation for all embeddings is CM. E[X]/P is CM
when roots have constant modulus; its finite adeles as polynomials. Cyclic prime-degree CM extension
with test character; compatible CM types; matched places. Base change map and Galois action on
finite adelic points of unitary groups. Places above a set, adelic matched pairs, basic
compatibilities of base change maps.
```

**Imports**  [`Lib.GaloisRep.BaseChange.OrbitClassSum`](Lib.GaloisRep.md#libgaloisrepbasechangeorbitclasssum), [`Lib.ClassField.Places.AdeleNorm`](Lib.ClassField.md#libclassfieldplacesadelenorm)

**Used by**  [`Lib.LocalGL.TraceFormula.ChangingSigns`](Lib.LocalGL.md#liblocalgltraceformulachangingsigns), [`Lib.GaloisRep.BaseChange.UnitaryRoots`](Lib.GaloisRep.md#libgaloisrepbasechangeunitaryroots), [`Lib.GaloisRep.BaseChange.TwistedTraceSum`](Lib.GaloisRep.md#libgaloisrepbasechangetwistedtracesum)

## Lib.GaloisRep.LocalGlobal.ParahoricTypeLabel

[Source](../../GRH/src/Lib/GaloisRep/LocalGlobal/ParahoricTypeLabel.lean) · 53 lines in the indexed edition

```text
Part of: Local-global compatibility at tame level, away from and at l (known result; see
Lib.GaloisRep.LocalGlobal.LabelCompatibility).

This file: Parahoric types and depth-zero labels; type implies label by Frobenius reciprocity.
```

**Imports**  [`Lib.General.LinearAlgebra.BlockMatrices`](Lib.General.md#libgenerallinearalgebrablockmatrices), [`Lib.LocalGL.Shintani.ShintaniLifting`](Lib.LocalGL.md#liblocalglshintanishintanilifting)

**Used by**  [`Lib.GaloisRep.BaseChange.BaseChangeLabel`](Lib.GaloisRep.md#libgaloisrepbasechangebasechangelabel)

## Lib.GaloisRep.Pseudocharacter.SemisimpleReps

[Source](../../GRH/src/Lib/GaloisRep/Pseudocharacter/SemisimpleReps.lean) · 161 lines in the indexed edition

```text
Part of: Pseudocharacters, Brauer–Nesbitt, Clifford; compact subgroups of GL_n stabilise a
lattice (known result; see Lib.GaloisRep.Pseudocharacter.FibreSum).

This file: Wedderburn tools, Brauer-Nesbitt, Clifford, representation from a trace, continuity from
the trace.
```

**Imports**  [`Lib.General.LinearAlgebra.CommonEigenvectors`](Lib.General.md#libgenerallinearalgebracommoneigenvectors)

**Used by**  [`Lib.GaloisRep.Pseudocharacter.FibreSum`](Lib.GaloisRep.md#libgaloisreppseudocharacterfibresum)

## Lib.GaloisRep.Pseudocharacter.FibreSum

[Source](../../GRH/src/Lib/GaloisRep/Pseudocharacter/FibreSum.lean) · 185 lines in the indexed edition

```text
Known result: pseudocharacters, Brauer–Nesbitt, Clifford, and the fact that compact subgroups of
GL_n stabilise a lattice. The hypothesis of `exists_rep_of_pseudo` asks for all polynomial
identities among traces, not only the Frobenius
identity, so no invariant theory is needed. Semisimple means a non-degenerate trace form on the span
of the image, in characteristic 0, and limits of traces and continuity from the trace are added.
Source: R. Taylor, Galois representations associated to Siegel modular forms of low weight, Duke
Math. J. 63 (1991), Theorem 1; R. Rouquier, Caractérisation des caractères et pseudo-caractères, J.
Algebra 180 (1996); K. Conrad, Compact subgroups of GL_n(Qbar_p) (note).

This file: Cancelling disjoint sets of characters from two semisimple representations with equal
trace differences. Traces of powers determine eigenvalues and characteristic polynomials in
characteristic zero. Functions obeying all trace identities are traces of semisimple
representations. det(1 - cN) as product over eigenvalues. A vanishing finite sum descends along a
map, weighted by fibre sizes.
```

**Imports**  [`Lib.GaloisRep.Pseudocharacter.SemisimpleReps`](Lib.GaloisRep.md#libgaloisreppseudocharactersemisimplereps)

**Used by**  [`Lib.ClassField.Chebotarev.FrobeniusFilter`](Lib.ClassField.md#libclassfieldchebotarevfrobeniusfilter), [`Lib.PadicHodge.Characters.UnramifiedPeriods`](Lib.PadicHodge.md#libpadichodgecharactersunramifiedperiods), [`Lib.Shimura.Transfer.MarkedPairs`](Lib.Shimura.md#libshimuratransfermarkedpairs)

## Lib.GaloisRep.BaseChange.UnitaryRoots

[Source](../../GRH/src/Lib/GaloisRep/BaseChange/UnitaryRoots.lean) · 154 lines in the indexed edition

```text
Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

Part of: Landherr's Hasse principle for hermitian forms; weak approximation for unitary groups
(known result; see Lib.Adelic.Landherr.Landherr).

This file: Hasse principle for norms in one CM field via reciprocity and Hasse's norm theorem.
Adelically split unitary cocycles split rationally (Landherr); normal matrices are semisimple.
Polynomial roots inverting the norm map; products of local matching pairs.
```

**Imports**  [`Lib.GaloisRep.BaseChange.BaseChangePlaces`](Lib.GaloisRep.md#libgaloisrepbasechangebasechangeplaces), [`Lib.Adelic.Landherr.Landherr`](Lib.Adelic.md#libadeliclandherrlandherr), [`Lib.ClassField.Global.Avatars`](Lib.ClassField.md#libclassfieldglobalavatars)

**Used by**  [`Lib.GaloisRep.BaseChange.WeilDataExtension`](Lib.GaloisRep.md#libgaloisrepbasechangeweildataextension)

## Lib.GaloisRep.BaseChange.WeilDataExtension

[Source](../../GRH/src/Lib/GaloisRep/BaseChange/WeilDataExtension.lean) · 128 lines in the indexed edition

```text
Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: An adelic polynomial root of the norm can be corrected to a rational one. Splitting data
for the Weil representation pass to suitably unramified CM extensions.
```

**Imports**  [`Lib.GaloisRep.BaseChange.UnitaryRoots`](Lib.GaloisRep.md#libgaloisrepbasechangeunitaryroots)

**Used by**  [`Lib.GaloisRep.BaseChange.BaseChangeEigenchar`](Lib.GaloisRep.md#libgaloisrepbasechangebasechangeeigenchar)

## Lib.GaloisRep.Main.HeckeOperatorOfFunction

[Source](../../GRH/src/Lib/GaloisRep/Main/HeckeOperatorOfFunction.lean) · 43 lines in the indexed edition

```text
Part of: Galois representations attached to forms on definite unitary groups (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local matching)
(known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

This file: Hecke polynomial coefficients, monic of degree n; jumps are distinct. Left translation;
operators attached to test functions and their products with Hecke operators.
```

**Imports**  [`Lib.Shimura.IntegralModel.NeatLevel`](Lib.Shimura.md#libshimuraintegralmodelneatlevel)

**Used by**  [`Lib.LocalGL.Iwahori.IwahoriInjective`](Lib.LocalGL.md#liblocalgliwahoriiwahoriinjective), [`Lib.GaloisRep.Division.MultiplicityFreeSum`](Lib.GaloisRep.md#libgaloisrepdivisionmultiplicityfreesum)

## Lib.GaloisRep.BaseChange.ParahoricColumns

[Source](../../GRH/src/Lib/GaloisRep/BaseChange/ParahoricColumns.lean) · 152 lines in the indexed edition

```text
Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

Part of: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t I
(known result; see Lib.LocalGL.Tadic.ChainLemma).

This file: Local matching of pro-p Iwahori double cosets of t and its norm. Sums over columns of a
parahoric, counting vectors by last non-zero coordinate.
```

**Imports**  [`Lib.LocalGL.Iwahori.HeckeCounts`](Lib.LocalGL.md#liblocalgliwahoriheckecounts)

**Used by**  [`Lib.GaloisRep.BaseChange.BaseChangeEigenchar`](Lib.GaloisRep.md#libgaloisrepbasechangebasechangeeigenchar), [`Lib.LocalGL.Iwahori.HeckeOnLineStabiliser`](Lib.LocalGL.md#liblocalgliwahoriheckeonlinestabiliser)

## Lib.GaloisRep.LocalGlobal.LocalTranslates

[Source](../../GRH/src/Lib/GaloisRep/LocalGlobal/LocalTranslates.lean) · 100 lines in the indexed edition

```text
Part of: Local-global compatibility at tame level, away from and at l (known result; see
Lib.GaloisRep.LocalGlobal.LabelCompatibility).

Part of: Congruence subgroups and level structures of adelic groups (known result; see
Lib.Adelic.Unitary.CongruenceLevel).

Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms (known
result; see Lib.Adelic.CuspForms.Petersson).

This file: Forms spherical off S; simultaneous diagonalisation of Hecke operators; levels off finite
sets. Local component of a form: smooth, admissible, translates keep the Hecke eigensystem.
```

**Imports**  [`Lib.LocalGL.Iwahori.SortedExponents`](Lib.LocalGL.md#liblocalgliwahorisortedexponents), [`Lib.Adelic.CuspForms.FormRepresentation`](Lib.Adelic.md#libadeliccuspformsformrepresentation)

**Used by**  [`Lib.GaloisRep.BaseChange.TwistedTraceSum`](Lib.GaloisRep.md#libgaloisrepbasechangetwistedtracesum), [`Lib.GaloisRep.Main.AttachedDefs`](Lib.GaloisRep.md#libgaloisrepmainattacheddefs), [`Lib.GaloisRep.EvenRank.ThetaLift`](Lib.GaloisRep.md#libgaloisrepevenrankthetalift)

## Lib.GaloisRep.BaseChange.TwistedTraceSum

[Source](../../GRH/src/Lib/GaloisRep/BaseChange/TwistedTraceSum.lean) · 114 lines in the indexed edition

```text
Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

This file: Level decomposition and commuting families of local and spherical operators for the trace
comparison. Twisted trace of Hecke operator on definite unitary group as weighted orbital sum.
```

**Imports**  [`Lib.GaloisRep.BaseChange.BaseChangePlaces`](Lib.GaloisRep.md#libgaloisrepbasechangebasechangeplaces), [`Lib.GaloisRep.LocalGlobal.LocalTranslates`](Lib.GaloisRep.md#libgaloisreplocalgloballocaltranslates)

**Used by**  [`Lib.GaloisRep.BaseChange.BaseChangeWeight`](Lib.GaloisRep.md#libgaloisrepbasechangebasechangeweight)

## Lib.GaloisRep.BaseChange.BaseChangeWeight

[Source](../../GRH/src/Lib/GaloisRep/BaseChange/BaseChangeWeight.lean) · 158 lines in the indexed edition

```text
Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

This file: Matching of spherical Hecke functions at places splitting completely in the extension.
Twisted character of base-changed weight equals character at the norm.
```

**Imports**  [`Lib.GaloisRep.BaseChange.TwistedTraceSum`](Lib.GaloisRep.md#libgaloisrepbasechangetwistedtracesum)

**Used by**  [`Lib.GaloisRep.BaseChange.BaseChangeLevel`](Lib.GaloisRep.md#libgaloisrepbasechangebasechangelevel)

## Lib.GaloisRep.BaseChange.BaseChangeLevel

[Source](../../GRH/src/Lib/GaloisRep/BaseChange/BaseChangeLevel.lean) · 109 lines in the indexed edition

```text
Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

This file: Tame levels; matching of unit functions at principal congruence level, keeping unramified
places maximal.
```

**Imports**  [`Lib.GaloisRep.BaseChange.BaseChangeWeight`](Lib.GaloisRep.md#libgaloisrepbasechangebasechangeweight)

**Used by**  [`Lib.GaloisRep.BaseChange.BaseChangeEigenchar`](Lib.GaloisRep.md#libgaloisrepbasechangebasechangeeigenchar)

## Lib.GaloisRep.BaseChange.BaseChangeEigenchar

[Source](../../GRH/src/Lib/GaloisRep/BaseChange/BaseChangeEigenchar.lean) · 311 lines in the indexed edition

```text
Known result: cyclic base change of prime degree for definite unitary groups (weak lift, local
matching). Only existence is proved, for a lift from U(n) over E to U(n) over E' (not GL_n), with
E'/E tame and E containing enough roots of unity. Hecke polynomials match where the place splits
completely and an auxiliary character is trivial, tame types are kept, and class sums are compared
directly, without stabilisation. Source: J.-P. Labesse, Changement de base CM et séries discrètes,
in On the stabilization of the trace formula, 2011, Cor. 5.3, and Cohomologie, stabilisation et
changement de base, Astérisque 257, 1999; J. Arthur and L. Clozel, Simple algebras, base change, and
the advanced theory of the trace formula, Ann. Math. Studies 120, 1989; local matching after P.
Scholze, The Langlands-Kottwitz approach for some simple Shimura varieties, 2013, Prop. 2.1 (norms
inverted inside O[γ]) and J.-P. Labesse, Fonctions élémentaires et lemme fondamental pour le
changement de base stable, Duke Math. J. 61, 1990.

This file: Twisted trace over E' is proportional to trace over E for matching functions. Existence
of weak prime-degree base change for definite unitary groups with matched local data. Base change
keeps a pro-p Iwahori eigencharacter, composed with the norm.
```

**Imports**  [`Lib.GaloisRep.BaseChange.WeilDataExtension`](Lib.GaloisRep.md#libgaloisrepbasechangeweildataextension), [`Lib.GaloisRep.BaseChange.ParahoricColumns`](Lib.GaloisRep.md#libgaloisrepbasechangeparahoriccolumns), [`Lib.GaloisRep.BaseChange.BaseChangeLevel`](Lib.GaloisRep.md#libgaloisrepbasechangebasechangelevel)

**Used by**  [`Lib.GaloisRep.BaseChange.BaseChangeLabel`](Lib.GaloisRep.md#libgaloisrepbasechangebasechangelabel), [`Lib.GaloisRep.Main.AttachedDeterminant`](Lib.GaloisRep.md#libgaloisrepmainattacheddeterminant)

## Lib.GaloisRep.BaseChange.BaseChangeLabel

[Source](../../GRH/src/Lib/GaloisRep/BaseChange/BaseChangeLabel.lean) · 107 lines in the indexed edition

```text
Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

This file: Base change keeps a depth-zero label at an inert place via Shintani lift.
```

**Imports**  [`Lib.GaloisRep.LocalGlobal.ParahoricTypeLabel`](Lib.GaloisRep.md#libgaloisreplocalglobalparahorictypelabel), [`Lib.GaloisRep.BaseChange.BaseChangeEigenchar`](Lib.GaloisRep.md#libgaloisrepbasechangebasechangeeigenchar)

**Used by**  [`Lib.GaloisRep.LocalGlobal.LabelCompatibility`](Lib.GaloisRep.md#libgaloisreplocalgloballabelcompatibility)

## Lib.GaloisRep.LocalGlobal.TameExponent

[Source](../../GRH/src/Lib/GaloisRep/LocalGlobal/TameExponent.lean) · 75 lines in the indexed edition

```text
Part of: Local-global compatibility at tame level, away from and at l (known result; see
Lib.GaloisRep.LocalGlobal.LabelCompatibility).

This file: Fundamental tame characters of inertia; existence of exponents; link with local
reciprocity.
```

**Imports**  [`Lib.ClassField.Local.ArtinMapAtPlace`](Lib.ClassField.md#libclassfieldlocalartinmapatplace), [`Lib.LocalGL.Green.GreenTau`](Lib.LocalGL.md#liblocalglgreengreentau)

**Used by**  [`Lib.GaloisRep.Main.AvatarCompatibility`](Lib.GaloisRep.md#libgaloisrepmainavatarcompatibility)

## Lib.GaloisRep.Division.MultiplicityFreeSum

[Source](../../GRH/src/Lib/GaloisRep/Division/MultiplicityFreeSum.lean) · 201 lines in the indexed edition

```text
In one step of a known theorem
(Galois representations for definite unitary groups),
degree-n polynomials kill most Frobenius elements and a cocharacter with very different exponents
forces rank n. In the literature, Frobenius polynomial relations on a dense set determine a
representation when the n-dimensional one is known and large. Related work: Boston–Lenstra–Ribet
1991; Nekovář, Eichler–Shimura relations and semisimplicity, 2018; Fayad–Nekovář 2019; Harris–Taylor
2001, VII.1.8.

Part of: ℓ-adic avatar of an algebraic Hecke character and its local behaviour (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

Part of: Galois representations attached to forms on definite unitary groups (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

This file: Degree-n killing polynomials and free cocharacter weights force rank n and characteristic
polynomials. Twisting a Galois representation by an algebraic Hecke character shifts weights and
Hecke polynomials. Sum of distinct irreducible constituents keeps goodness, occurring weights and
killing polynomial.
```

**Imports**  [`Lib.GaloisRep.Main.HeckeOperatorOfFunction`](Lib.GaloisRep.md#libgaloisrepmainheckeoperatoroffunction), [`Lib.PadicHodge.Characters.LocalCharacters`](Lib.PadicHodge.md#libpadichodgecharacterslocalcharacters)

**Used by**  [`Lib.GaloisRep.Main.SeedRepresentation`](Lib.GaloisRep.md#libgaloisrepmainseedrepresentation)

## Lib.GaloisRep.Main.AttachedDefs

[Source](../../GRH/src/Lib/GaloisRep/Main/AttachedDefs.lean) · 29 lines in the indexed edition

```text
Part of: Galois representations attached to forms on definite unitary groups (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

This file: Definition of attached representation and statement of the main theorem.
```

**Imports**  [`Lib.GaloisRep.Main.LocalEmbedding`](Lib.GaloisRep.md#libgaloisrepmainlocalembedding), [`Lib.ClassField.Chebotarev.FrobeniusFilter`](Lib.ClassField.md#libclassfieldchebotarevfrobeniusfilter), [`Lib.GaloisRep.LocalGlobal.LocalTranslates`](Lib.GaloisRep.md#libgaloisreplocalgloballocaltranslates)

**Used by**  [`Lib.GaloisRep.Main.SplitPlaceCount`](Lib.GaloisRep.md#libgaloisrepmainsplitplacecount)

## Lib.GaloisRep.Main.SplitPlaceCount

[Source](../../GRH/src/Lib/GaloisRep/Main/SplitPlaceCount.lean) · 34 lines in the indexed edition

```text
Part of: Galois representations attached to forms on definite unitary groups (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

This file: Enough places above a split quadratic place, using roots of unity.
```

**Imports**  [`Lib.Shimura.HeckeTower.WildType`](Lib.Shimura.md#libshimurahecketowerwildtype), [`Lib.GaloisRep.Main.AttachedDefs`](Lib.GaloisRep.md#libgaloisrepmainattacheddefs)

**Used by**  [`Lib.Shimura.Transfer.PELDataExistence`](Lib.Shimura.md#libshimuratransferpeldataexistence), [`Lib.GaloisRep.WeightCongruence.WeightCongruence`](Lib.GaloisRep.md#libgaloisrepweightcongruenceweightcongruence)

## Lib.GaloisRep.HodgeTateCocharacter.HodgeTateCocharacter

[Source](../../GRH/src/Lib/GaloisRep/HodgeTateCocharacter/HodgeTateCocharacter.lean) · 24 lines in the indexed edition

```text
Known result: The Hodge-Tate cocharacter lies in the algebraic monodromy group. The result is
stated on coordinates in C_p, without algebraic groups or Tannakian categories. It says that a
polynomial that vanishes at the cyclotomically twisted Galois translates of a point, near the
identity, vanishes along the one-parameter torus. Source: Serre, Groupes algébriques associés aux
modules de Hodge-Tate, Astérisque 65 (1979), §1; Sen, Ann. of Math. 97 (1973).

This file: Hodge–Tate cocharacter lies in the Zariski closure of the image near the identity.
```

**Imports**  [`Lib.PadicHodge.Crystalline.HodgeTateFrame`](Lib.PadicHodge.md#libpadichodgecrystallinehodgetateframe)

**Used by**  [`Lib.GaloisRep.Main.SeedRepresentation`](Lib.GaloisRep.md#libgaloisrepmainseedrepresentation)

## Lib.GaloisRep.Main.SeedRepresentation

[Source](../../GRH/src/Lib/GaloisRep/Main/SeedRepresentation.lean) · 161 lines in the indexed edition

```text
Part of: Galois representations attached to forms on definite unitary groups (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

This file: Galois representation from geometry for odd-rank forms of cuspidal type and free
weights.
```

**Imports**  [`Lib.GaloisRep.Division.MultiplicityFreeSum`](Lib.GaloisRep.md#libgaloisrepdivisionmultiplicityfreesum), [`Lib.Shimura.Transfer.PELDataExistence`](Lib.Shimura.md#libshimuratransferpeldataexistence), [`Lib.Cohomology.PointClass.GaloisRep`](Lib.Cohomology.md#libcohomologypointclassgaloisrep), [`Lib.Shimura.IntegralModel.ModelExistence`](Lib.Shimura.md#libshimuraintegralmodelmodelexistence), [`Lib.GaloisRep.HodgeTateCocharacter.HodgeTateCocharacter`](Lib.GaloisRep.md#libgaloisrephodgetatecocharacterhodgetatecocharacter)

**Used by**  [`Lib.GaloisRep.Main.AvatarCompatibility`](Lib.GaloisRep.md#libgaloisrepmainavatarcompatibility)

## Lib.GaloisRep.WeightCongruence.WeightCongruence

[Source](../../GRH/src/Lib/GaloisRep/WeightCongruence/WeightCongruence.lean) · 277 lines in the indexed edition

```text
Known result: Density of algebraic vectors, congruences to supercuspidal types, and limits of
eigensystems. For definite unitary groups, a form is an l-adic uniform limit of forms with very
different weight gaps at some embeddings and a prescribed character on the level, such as a wild
type. There is no completed cohomology here, and there are no congruences modulo powers of l.
Source: M. Emerton, V. Paškūnas, On the density of supercuspidal points of fixed regular weight, J.
Éc. polytech. Math. 7 (2020); J. Fintzen, S. W. Shin, Congruences of algebraic automorphic forms and
supercuspidal representations, Camb. J. Math. 9 (2021); Kaplansky, Proc. AMS 1 (1950).

Known result: Non-archimedean Stone–Weierstrass theorem for modules (localisation form). The form
here is for scalar-valued functions on a compact space over an ultrametric normed field. A
continuous function that agrees with some member of a subspace on each level set of the subspace's
multipliers lies in the closure of the subspace. Source: Dieudonné 1944; Kaplansky, The Weierstrass
theorem in fields with valuations (1950); module form as in Prolla, Approximation of Vector Valued
Functions (1977) and Topics in Functional Analysis over Valued Division Rings (1982).

This file: Ultrametric Stone-Weierstrass for modules; density of matrix coefficients of lacunary
weights. The l-adic model of an algebraic modular form: weight moved to l. Chebotarev uniqueness: a
Hecke system determines the trace of attached representations. A form is an l-adic uniform limit of
typed forms with free weights.
```

**Imports**  [`Lib.Adelic.CuspForms.ClassReps`](Lib.Adelic.md#libadeliccuspformsclassreps), [`Lib.GaloisRep.Main.SplitPlaceCount`](Lib.GaloisRep.md#libgaloisrepmainsplitplacecount)

**Used by**  [`Lib.ClassField.Grunwald.Grunwald`](Lib.ClassField.md#libclassfieldgrunwaldgrunwald), [`New.Selmer.TwistTheorem`](New.Selmer.md#newselmertwisttheorem)

## Lib.GaloisRep.Main.AttachedDeterminant

[Source](../../GRH/src/Lib/GaloisRep/Main/AttachedDeterminant.lean) · 264 lines in the indexed edition

```text
Known result: Grunwald–Wang theorem in prime exponent. It is proved here for prime exponent over
a totally complex field, and the character also agrees with the given one on units at all primes of
degree above one. A CM extension of prime degree with prescribed tame completion at a split place
follows. Source: Artin–Tate, Class Field Theory (1968), ch. X; S. Wang, Grunwald–Wang theorem, an
effective version, arXiv 1401.0389 (2014).

Part of: Galois representations attached to forms on definite unitary groups (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

This file: Field cut out by χχ^c is CM of prime degree, with norm-detecting character. CM extension
of prime degree with prescribed tame completion at a split place. Auxiliary quadratic CM extension
containing imaginary quadratic field, split at given places. Local properties descend from the
base-changed form's representation to the original one. Determinant of an attached Galois
representation is the avatar of the twisted central character.
```

**Imports**  [`Lib.PadicHodge.Characters.LocalCharacters`](Lib.PadicHodge.md#libpadichodgecharacterslocalcharacters), [`Lib.ClassField.Grunwald.Grunwald`](Lib.ClassField.md#libclassfieldgrunwaldgrunwald), [`Lib.GaloisRep.BaseChange.BaseChangeEigenchar`](Lib.GaloisRep.md#libgaloisrepbasechangebasechangeeigenchar), [`Lib.Weil.DualPair.PairSumNegation`](Lib.Weil.md#libweildualpairpairsumnegation)

**Used by**  [`Lib.GaloisRep.Main.AvatarCompatibility`](Lib.GaloisRep.md#libgaloisrepmainavatarcompatibility)

## Lib.GaloisRep.Main.AvatarCompatibility

[Source](../../GRH/src/Lib/GaloisRep/Main/AvatarCompatibility.lean) · 193 lines in the indexed edition

```text
Known result: Galois representations attached to forms on definite unitary groups. For the
standard definite form and a CM field with enough roots of unity, Hecke polynomials are l-adically
close to characteristic polynomials at most Frobenius elements and kill Frobenius at spherical split
places. The proof uses l-adic limits, one quadratic descent and theta lifts for even rank, with no
eigenvariety or patching. Source: Chenevier, Harris, Construction of automorphic Galois
representations II, Camb. J. Math. 1 (2013), Thm 3.2.3; with Labesse, Changement de base CM et
séries discrètes (2011), Cor. 5.3, and Barnet-Lamb, Gee, Geraghty, Taylor, Potential automorphy and
change of weight (2014), Thm 2.1.1.

Known result: ℓ-adic avatar of an algebraic Hecke character and its local behaviour. Existence is
given over totally complex fields. For the CM fields used here, the behaviour at places above ℓ is
read from the rank-one case of the Galois representations built in this file
(`sphericalCompat_of_odd`) rather than from Lubin–Tate theory. Source: J.-P. Serre, Abelian ℓ-adic
representations and elliptic curves, 1968, II–III (locally algebraic = Hodge–Tate, Tate's theorem);
B. Conrad, Lifting global representations with local properties, App. B (crystalline case).

This file: Galois representations for all eigenforms of odd rank, by l-adic limits of seeds. Descent
of the Galois representation along quadratic steps, replacing the patching lemma. Local-global
compatibility of l-adic avatars of algebraic Hecke characters at all finite places.
```

**Imports**  [`Lib.GaloisRep.LocalGlobal.TameExponent`](Lib.GaloisRep.md#libgaloisreplocalglobaltameexponent), [`Lib.GaloisRep.Main.SeedRepresentation`](Lib.GaloisRep.md#libgaloisrepmainseedrepresentation), [`Lib.GaloisRep.Main.AttachedDeterminant`](Lib.GaloisRep.md#libgaloisrepmainattacheddeterminant)

**Used by**  [`Lib.GaloisRep.Main.SphericalAllRanks`](Lib.GaloisRep.md#libgaloisrepmainsphericalallranks), [`New.Selmer.LevelPlacesChosen`](New.Selmer.md#newselmerlevelplaceschosen)

## Lib.GaloisRep.EvenRank.ThetaLift

[Source](../../GRH/src/Lib/GaloisRep/EvenRank/ThetaLift.lean) · 84 lines in the indexed edition

```text
Known result: the theta lift to larger rank, the step that reduces even rank to odd rank. Here a
non-zero theta lift in the convergent range from definite U(n) to U(n+s), s > n, replaces endoscopic
transfer. It keeps spherical places, and its Hecke polynomials are twisted and gain the string of a
character of U(1). Source: Blasius, Rogawski, Motives for Hilbert modular forms, Invent. Math. 114
(1993) and Shin, Ann. of Math. 173 (2011) for the idea (endoscopic transfer to odd rank); Harris,
Soudry, Taylor, Invent. Math. 112 (1993) for theta lifts with a varying character.

This file: Nonzero theta lift to larger rank; Hecke polynomials twisted and gaining a string.
```

**Imports**  [`Lib.LocalGL.Tadic.ChainLemma`](Lib.LocalGL.md#liblocalgltadicchainlemma), [`Lib.GaloisRep.LocalGlobal.LocalTranslates`](Lib.GaloisRep.md#libgaloisreplocalgloballocaltranslates), [`Lib.Weil.CompactLift.RallisFormula`](Lib.Weil.md#libweilcompactliftrallisformula)

**Used by**  [`Lib.GaloisRep.Main.SphericalAllRanks`](Lib.GaloisRep.md#libgaloisrepmainsphericalallranks), [`Lib.Weil.Fock.ReproducingFormula`](Lib.Weil.md#libweilfockreproducingformula)

## Lib.GaloisRep.Main.SphericalAllRanks

[Source](../../GRH/src/Lib/GaloisRep/Main/SphericalAllRanks.lean) · 85 lines in the indexed edition

```text
Part of: Galois representations attached to forms on definite unitary groups (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

This file: Galois representations for eigenforms of any rank, compatible at spherical places.
```

**Imports**  [`Lib.GaloisRep.Main.AvatarCompatibility`](Lib.GaloisRep.md#libgaloisrepmainavatarcompatibility), [`Lib.GaloisRep.EvenRank.ThetaLift`](Lib.GaloisRep.md#libgaloisrepevenrankthetalift)

**Used by**  [`Lib.GaloisRep.LocalGlobal.EigencharCompatibility`](Lib.GaloisRep.md#libgaloisreplocalglobaleigencharcompatibility), [`Lib.Adelic.CuspForms.BaseLevel`](Lib.Adelic.md#libadeliccuspformsbaselevel)

## Lib.GaloisRep.LocalGlobal.EigencharCompatibility

[Source](../../GRH/src/Lib/GaloisRep/LocalGlobal/EigencharCompatibility.lean) · 109 lines in the indexed edition

```text
Part of: Local-global compatibility at tame level, away from and at l (known result; see
Lib.GaloisRep.LocalGlobal.LabelCompatibility).

This file: Local-global compatibility for sorted tame Iwahori eigencharacters at split places.
```

**Imports**  [`Lib.GaloisRep.Main.SphericalAllRanks`](Lib.GaloisRep.md#libgaloisrepmainsphericalallranks)

**Used by**  [`Lib.GaloisRep.LocalGlobal.LabelCompatibility`](Lib.GaloisRep.md#libgaloisreplocalgloballabelcompatibility), [`Lib.GaloisRep.LocalGlobal.TypeFrobenius`](Lib.GaloisRep.md#libgaloisreplocalglobaltypefrobenius)

## Lib.GaloisRep.LocalGlobal.LabelCompatibility

[Source](../../GRH/src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean) · 75 lines in the indexed edition

```text
Known result: Local-global compatibility at tame level, away from and at l. It is treated at
split places only, for sorted tame Iwahori eigencharacters and for depth-zero types induced from a
squarefree type and characters of the determinant. It is stated as polynomials killing Weil or
inertia elements, without local Langlands, and is reduced to the spherical case by cyclic base
change. Source: Harris, Taylor, The geometry and cohomology of some simple Shimura varieties (2001);
Taylor, Yoshida, J. Amer. Math. Soc. 20 (2007); Barnet-Lamb, Gee, Geraghty, Taylor, Local-global
compatibility for l = p, II (2014), Thm 1.1.

This file: Compatibility on inertia for squarefree depth-zero types induced with characters of the
determinant.
```

**Imports**  [`Lib.GaloisRep.BaseChange.BaseChangeLabel`](Lib.GaloisRep.md#libgaloisrepbasechangebasechangelabel), [`Lib.GaloisRep.LocalGlobal.EigencharCompatibility`](Lib.GaloisRep.md#libgaloisreplocalglobaleigencharcompatibility)

**Used by**  [`New.GaloisRep.LabelUniqueness`](New.GaloisRep.md#newgaloisreplabeluniqueness), [`New.Selmer.LabelledColumns`](New.Selmer.md#newselmerlabelledcolumns)

## Lib.GaloisRep.LocalGlobal.TypeFrobenius

[Source](../../GRH/src/Lib/GaloisRep/LocalGlobal/TypeFrobenius.lean) · 79 lines in the indexed edition

```text
Part of: Local-global compatibility at tame level, away from and at l (known result; see
Lib.GaloisRep.LocalGlobal.LabelCompatibility).

This file: With one ramified character, U equals Frobenius where tame inertia acts non-trivially.
```

**Imports**  [`Lib.GaloisRep.LocalGlobal.EigencharCompatibility`](Lib.GaloisRep.md#libgaloisreplocalglobaleigencharcompatibility), [`Lib.Adelic.CuspForms.BaseLevel`](Lib.Adelic.md#libadeliccuspformsbaselevel)

**Used by**  [`New.Patching.OnePrimeTie`](New.Patching.md#newpatchingoneprimetie)
