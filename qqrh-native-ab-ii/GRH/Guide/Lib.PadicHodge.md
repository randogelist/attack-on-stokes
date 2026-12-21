# Lib.PadicHodge

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## Lib.PadicHodge.Crystalline.NonUnitalUnits

[Source](../../GRH/src/Lib/PadicHodge/Crystalline/NonUnitalUnits.lean) · 39 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius (known
result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).

This file: Sums over coset representatives are invariant under left translation. Galois descent:
invariants span vectors fixed by a Galois-closed subgroup of finite index (semilinear actions).
Spanning set contains a basis of columns; units along non-unital ring maps.
```

**Imports**  [`Lib.Adelic.Adeles.CoprimeValuation`](Lib.Adelic.md#libadelicadelescoprimevaluation)

**Used by**  [`Lib.ClassField.HeckeL.EulerProduct`](Lib.ClassField.md#libclassfieldheckeleulerproduct)

## Lib.PadicHodge.PeriodRings.CpIntegers

[Source](../../GRH/src/Lib/PadicHodge/PeriodRings/CpIntegers.lean) · 137 lines in the indexed edition

```text
Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
Lib.PadicHodge.PeriodRings.BdR).

This file: C_p, its integers, isometric Galois action; functoriality of tilt, untilt and Fontaine's
θ.
```

**Imports**  [`Lib.General.Algebra.AdicRingHomExt`](Lib.General.md#libgeneralalgebraadicringhomext), [`Lib.General.Algebra.RingActions`](Lib.General.md#libgeneralalgebraringactions), [`Lib.ClassField.Places.ProfiniteGalois`](Lib.ClassField.md#libclassfieldplacesprofinitegalois)

**Used by**  [`Lib.ClassField.Places.PadicDecomposition`](Lib.ClassField.md#libclassfieldplacespadicdecomposition), [`Lib.PadicHodge.PeriodRings.Ainf`](Lib.PadicHodge.md#libpadichodgeperiodringsainf), [`Lib.General.NumberTheory.StableLattice`](Lib.General.md#libgeneralnumbertheorystablelattice)

## Lib.PadicHodge.PeriodRings.Ainf

[Source](../../GRH/src/Lib/PadicHodge/PeriodRings/Ainf.lean) · 187 lines in the indexed edition

```text
Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
Lib.PadicHodge.PeriodRings.BdR).

This file: Tilt of O_C, A_inf, theta, epsilon, xi, mu, actions; tilt is algebraically closed.
```

**Imports**  [`Lib.PadicHodge.PeriodRings.CpIntegers`](Lib.PadicHodge.md#libpadichodgeperiodringscpintegers)

**Used by**  [`Lib.PadicHodge.PeriodRings.ThetaKernel`](Lib.PadicHodge.md#libpadichodgeperiodringsthetakernel), [`Lib.PadicComparison.Crystalline.CrystallineTests`](Lib.PadicComparison.md#libpadiccomparisoncrystallinecrystallinetests)

## Lib.PadicHodge.PeriodRings.ThetaKernel

[Source](../../GRH/src/Lib/PadicHodge/PeriodRings/ThetaKernel.lean) · 248 lines in the indexed edition

```text
Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
Lib.PadicHodge.PeriodRings.BdR).

This file: A_inf: kernel of θ, divisibility by μ and τ, φ-equations, completeness.
```

**Imports**  [`Lib.General.Algebra.SuccessiveApprox`](Lib.General.md#libgeneralalgebrasuccessiveapprox), [`Lib.PadicHodge.PeriodRings.Ainf`](Lib.PadicHodge.md#libpadichodgeperiodringsainf)

**Used by**  [`Lib.PadicHodge.PeriodRings.AmaxStructure`](Lib.PadicHodge.md#libpadichodgeperiodringsamaxstructure), [`Lib.PadicComparison.Descent.ReductionModP`](Lib.PadicComparison.md#libpadiccomparisondescentreductionmodp)

## Lib.PadicHodge.PeriodRings.AmaxStructure

[Source](../../GRH/src/Lib/PadicHodge/PeriodRings/AmaxStructure.lean) · 313 lines in the indexed edition

```text
General lemmas of commutative and general algebra (textbook or folklore).

Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
Lib.PadicHodge.PeriodRings.BdR).

This file: Adic extension of linear maps; existence of (p,z)-adic topological bases with
coordinates. Subgroup of multiples of n in an abelian group; link with adic filtration. Separated
module of bounded rank with regular parameters over complete base is finite free. Coordinates of an
adic topological basis: approximation, submodule membership, separation. Colmez's A_max, B_max^+,
B_max with Frobenius, Galois action and θ. A_max modulo p is a polynomial ring; how A_inf lies in
A_max.
```

**Imports**  [`Lib.PadicHodge.PeriodRings.ThetaKernel`](Lib.PadicHodge.md#libpadichodgeperiodringsthetakernel)

**Used by**  [`Lib.PadicHodge.PeriodRings.BdRPlus`](Lib.PadicHodge.md#libpadichodgeperiodringsbdrplus)

## Lib.PadicHodge.PeriodRings.BdRPlus

[Source](../../GRH/src/Lib/PadicHodge/PeriodRings/BdRPlus.lean) · 153 lines in the indexed edition

```text
Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
Lib.PadicHodge.PeriodRings.BdR).

This file: B_max^+ is a domain, kernel of theta; B_dR^+ is a discrete valuation ring.
```

**Imports**  [`Lib.PadicHodge.PeriodRings.AmaxStructure`](Lib.PadicHodge.md#libpadichodgeperiodringsamaxstructure)

**Used by**  [`Lib.PadicHodge.PeriodRings.BdR`](Lib.PadicHodge.md#libpadichodgeperiodringsbdr)

## Lib.PadicHodge.PeriodRings.BdR

[Source](../../GRH/src/Lib/PadicHodge/PeriodRings/BdR.lean) · 212 lines in the indexed edition

```text
Known result: Fontaine's period rings and the fundamental exact sequence. Here Colmez's B_max
stands in place of B_cris, the period t is built without logarithms, and regularity is proved
through a Kummer chart. Source: P. Colmez, Théorie d'Iwasawa des représentations de de Rham d'un
corps local, Ann. of Math. 148 (1998), III.2-III.3; J.-M. Fontaine, Le corps des périodes p-adiques,
Astérisque 223 (1994); X. Caruso, An introduction to p-adic period rings (2019), §3.

This file: The ideal W(m♭) and continuity of the Galois action on W(C♭) modulo p^m. Galois acts on
[ε]−1 by the cyclotomic character modulo its square. Existence of Fontaine's period t with φt = pt,
gt = χ(g)t, without logarithm. Frobenius contraction: solutions of ξ^n v = uφ(w) in A_max lie in
A_inf[1/p]. B_dR with Galois action, embedding of Q̄_p; surjectivity in the fundamental exact
sequence.
```

**Imports**  [`Lib.ClassField.Places.CyclotomicCharacter`](Lib.ClassField.md#libclassfieldplacescyclotomiccharacter), [`Lib.PadicHodge.PeriodRings.BdRPlus`](Lib.PadicHodge.md#libpadichodgeperiodringsbdrplus)

**Used by**  [`Lib.PadicHodge.Crystalline.Defs`](Lib.PadicHodge.md#libpadichodgecrystallinedefs), [`Lib.PadicComparison.Completion.RootSystems`](Lib.PadicComparison.md#libpadiccomparisoncompletionrootsystems)

## Lib.PadicHodge.Crystalline.Defs

[Source](../../GRH/src/Lib/PadicHodge/Crystalline/Defs.lean) · 113 lines in the indexed edition

```text
Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius
(known result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).

This file: Definitions: (potentially) crystalline, Hodge–Tate jumps, Weil pairs, linear Frobenius,
crystalline cocycles.
```

**Imports**  [`Lib.PadicHodge.PeriodRings.BdR`](Lib.PadicHodge.md#libpadichodgeperiodringsbdr)

**Used by**  [`Lib.GaloisRep.Main.LocalEmbedding`](Lib.GaloisRep.md#libgaloisrepmainlocalembedding), [`Lib.PadicHodge.TateSen.NearOne`](Lib.PadicHodge.md#libpadichodgetatesennearone)

## Lib.PadicHodge.TateSen.NearOne

[Source](../../GRH/src/Lib/PadicHodge/TateSen/NearOne.lean) · 118 lines in the indexed edition

```text
Known result: Ax–Sen–Tate theorem and Tate's vanishing of the invariants of C_p(i). Ax's theorem
is given for any subgroup, without the constant, and Tate's for H⁰ only, on any open subgroup, from
the boundedness of the normalised trace to Q_p. As a consequence, invariants of B_dR modulo a
submodule come from the base field. Source: J. Ax, Zeros of polynomials over local fields: the
Galois action, J. Algebra 15 (1970); J. Tate, p-divisible groups (1967), §3; see also
Fontaine–Ouyang 3.3-3.5 and Brinon–Conrad §14.

Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius (known
result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).

This file: Tate: normalised trace bounded on cyclotomic tower; H^0 of C_p(i) vanishes. Filter near
1, fixed field, embeddings of Q̄_p into C_p are Galois elements.
```

**Imports**  [`Lib.ClassField.Places.CyclotomicRamification`](Lib.ClassField.md#libclassfieldplacescyclotomicramification), [`Lib.PadicHodge.Crystalline.Defs`](Lib.PadicHodge.md#libpadichodgecrystallinedefs)

**Used by**  [`Lib.PadicHodge.TateSen.DeRhamFiltration`](Lib.PadicHodge.md#libpadichodgetatesenderhamfiltration)

## Lib.PadicHodge.TateSen.DeRhamFiltration

[Source](../../GRH/src/Lib/PadicHodge/TateSen/DeRhamFiltration.lean) · 65 lines in the indexed edition

```text
Part of: Ax–Sen–Tate theorem and Tate's vanishing of the invariants of C_p(i) (known result; see
Lib.PadicHodge.TateSen.NearOne).

Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
Lib.PadicHodge.PeriodRings.BdR).

This file: Filtration of B_dR by powers of t; Galois invariants of B_dR modulo submodules.
```

**Imports**  [`Lib.PadicHodge.TateSen.NearOne`](Lib.PadicHodge.md#libpadichodgetatesennearone)

**Used by**  [`Lib.PadicHodge.WachKisin.HodgeFrame`](Lib.PadicHodge.md#libpadichodgewachkisinhodgeframe), [`Lib.PadicHodge.PeriodRings.FundamentalKernel`](Lib.PadicHodge.md#libpadichodgeperiodringsfundamentalkernel)

## Lib.PadicHodge.WachKisin.HodgeFrame

[Source](../../GRH/src/Lib/PadicHodge/WachKisin/HodgeFrame.lean) · 347 lines in the indexed edition

```text
Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius (known
result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).

This file: Hodge–Tate maps of distinct weights are independent; jumps read from a basis of them.
Breuil–Kisin ring W[[z]] inside A_inf: definition, Frobenius, coordinates, Weierstrass division.
Hodge frame: invariant B_dR basis adapted to filtration, giving de Rham implies Hodge–Tate.
```

**Imports**  [`Lib.PadicHodge.TateSen.DeRhamFiltration`](Lib.PadicHodge.md#libpadichodgetatesenderhamfiltration)

**Used by**  [`Lib.PadicHodge.Crystalline.HodgeTateFrame`](Lib.PadicHodge.md#libpadichodgecrystallinehodgetateframe), [`Lib.PadicHodge.WachKisin.ChartScalars`](Lib.PadicHodge.md#libpadichodgewachkisinchartscalars), [`New.Selmer.DeterminantBound`](New.Selmer.md#newselmerdeterminantbound)

## Lib.PadicHodge.Crystalline.HodgeTateFrame

[Source](../../GRH/src/Lib/PadicHodge/Crystalline/HodgeTateFrame.lean) · 175 lines in the indexed edition

```text
Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius
(known result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).

This file: Base change of a bilinear pairing and its naturality. Admissibility passes to cyclotomic
twists, subgroups, images; basic rules of the period action. Potentially crystalline representations
are Hodge–Tate: frame over C_p and rank-many jumps.
```

**Imports**  [`Lib.PadicHodge.WachKisin.HodgeFrame`](Lib.PadicHodge.md#libpadichodgewachkisinhodgeframe)

**Used by**  [`Lib.PadicHodge.Limit.LimitDefs`](Lib.PadicHodge.md#libpadichodgelimitlimitdefs), [`Lib.GaloisRep.HodgeTateCocharacter.HodgeTateCocharacter`](Lib.GaloisRep.md#libgaloisrephodgetatecocharacterhodgetatecocharacter)

## Lib.PadicHodge.Limit.LimitDefs

[Source](../../GRH/src/Lib/PadicHodge/Limit/LimitDefs.lean) · 29 lines in the indexed edition

```text
Part of: Limits of crystalline representations with bounded weights are crystalline (known
result; see Lib.PadicHodge.Limit.LocalLimit).

This file: A_max periods embed in B_max periods; crystalline with weights in [0,h]; bundled
representations.
```

**Imports**  [`Lib.PadicHodge.Crystalline.HodgeTateFrame`](Lib.PadicHodge.md#libpadichodgecrystallinehodgetateframe)

**Used by**  [`Lib.PadicHodge.Crystalline.Jumps`](Lib.PadicHodge.md#libpadichodgecrystallinejumps)

## Lib.PadicHodge.Crystalline.Jumps

[Source](../../GRH/src/Lib/PadicHodge/Crystalline/Jumps.lean) · 229 lines in the indexed edition

```text
Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius
(known result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).

This file: Diagonal Galois action on B tensor T written in matrix coordinates. Crystalline cocycles:
functoriality, coboundaries, cocycle rule, saturation. Hodge–Tate weights under base change, twists,
duals, subobjects, restriction of scalars.
```

**Imports**  [`Lib.PadicHodge.Limit.LimitDefs`](Lib.PadicHodge.md#libpadichodgelimitlimitdefs)

**Used by**  [`Lib.PadicHodge.WachKisin.KummerChart`](Lib.PadicHodge.md#libpadichodgewachkisinkummerchart), [`Lib.PadicHodge.BlochKato.CocycleContinuity`](Lib.PadicHodge.md#libpadichodgeblochkatococyclecontinuity)

## Lib.PadicHodge.WachKisin.ChartScalars

[Source](../../GRH/src/Lib/PadicHodge/WachKisin/ChartScalars.lean) · 237 lines in the indexed edition

```text
Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

This file: Maps θφ^{-n}; tilt elements fixed by the fixer of S approximated from S (Ax). S-linear
maps extend from A_inf to B+; closure of S[1/p] and its properties.
```

**Imports**  [`Lib.PadicHodge.WachKisin.HodgeFrame`](Lib.PadicHodge.md#libpadichodgewachkisinhodgeframe)

**Used by**  [`Lib.PadicHodge.WachKisin.PeriodMatrixBasis`](Lib.PadicHodge.md#libpadichodgewachkisinperiodmatrixbasis)

## Lib.PadicHodge.WachKisin.PeriodMatrixBasis

[Source](../../GRH/src/Lib/PadicHodge/WachKisin/PeriodMatrixBasis.lean) · 150 lines in the indexed edition

```text
Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

This file: Kisin lattice of a period matrix is free and dense up to p-powers.
```

**Imports**  [`Lib.PadicHodge.WachKisin.ChartScalars`](Lib.PadicHodge.md#libpadichodgewachkisinchartscalars)

**Used by**  [`Lib.PadicHodge.WachKisin.KummerChartExists`](Lib.PadicHodge.md#libpadichodgewachkisinkummerchartexists), [`Lib.PadicHodge.WachKisin.PeriodMatrixFrame`](Lib.PadicHodge.md#libpadichodgewachkisinperiodmatrixframe)

## Lib.PadicHodge.WachKisin.KummerChartExists

[Source](../../GRH/src/Lib/PadicHodge/WachKisin/KummerChartExists.lean) · 202 lines in the indexed edition

```text
Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
Lib.PadicHodge.PeriodRings.BdR).

This file: Weil pairs (s, m): products, powers, uniqueness of m. Embedding of W(F_q)
into algebraic closure of Q_p via θ; fixers agree. Action of Frobenius and Galois group on A_inf,
W(C^♭); Teichmüller roots of unity. Every p-adic field has a Kummer chart from a uniformiser and its
root tower.
```

**Imports**  [`Lib.PadicHodge.WachKisin.PeriodMatrixBasis`](Lib.PadicHodge.md#libpadichodgewachkisinperiodmatrixbasis), [`Lib.GaloisRep.Main.LocalEmbedding`](Lib.GaloisRep.md#libgaloisrepmainlocalembedding), [`Lib.General.NumberTheory.Valuation`](Lib.General.md#libgeneralnumbertheoryvaluation)

**Used by**  [`Lib.PadicHodge.WachKisin.KummerChart`](Lib.PadicHodge.md#libpadichodgewachkisinkummerchart)

## Lib.PadicHodge.WachKisin.KummerChart

[Source](../../GRH/src/Lib/PadicHodge/WachKisin/KummerChart.lean) · 176 lines in the indexed edition

```text
Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
Lib.PadicHodge.PeriodRings.BdR).

This file: Regularity of B_max: invariant fractions lie in W[1/p], via a Kummer chart. Kisin's ring
W[[z]] in A_inf, primes φ^a E, Galois congruences, different bound.
```

**Imports**  [`Lib.General.Groups.ResidualIrreducibility`](Lib.General.md#libgeneralgroupsresidualirreducibility), [`Lib.PadicHodge.Crystalline.Jumps`](Lib.PadicHodge.md#libpadichodgecrystallinejumps), [`Lib.PadicHodge.WachKisin.KummerChartExists`](Lib.PadicHodge.md#libpadichodgewachkisinkummerchartexists)

**Used by**  [`Lib.PadicHodge.Crystalline.RegularityFrobenius`](Lib.PadicHodge.md#libpadichodgecrystallineregularityfrobenius), [`Lib.PadicHodge.WachKisin.DeRhamValues`](Lib.PadicHodge.md#libpadichodgewachkisinderhamvalues)

## Lib.PadicHodge.Crystalline.RegularityFrobenius

[Source](../../GRH/src/Lib/PadicHodge/Crystalline/RegularityFrobenius.lean) · 245 lines in the indexed edition

```text
Known result: Potentially crystalline representations, Hodge–Tate weights and the Weil–Deligne
Frobenius. The file uses abstract modules over any p-adic coefficient ring, takes Colmez's B_max as
period ring, and defines crystalline by the condition that the invariants span. Polynomials killing
one linear Frobenius replace the Weil–Deligne representation. Source: J.-M. Fontaine,
Représentations p-adiques semi-stables (Exp. III §1, §5) and Représentations l-adiques
potentiellement semi-stables (Exp. VIII 2.3), Astérisque 223 (1994); O. Brinon, B. Conrad, CMI
Summer School notes on p-adic Hodge theory (2009), 2.3.1, 5.2.1, 6.3, 9.1–9.3.

This file: Admissibility under subobjects, tensors, duals; the linear Weil–Deligne Frobenius and
killing polynomials.
```

**Imports**  [`Lib.PadicHodge.WachKisin.KummerChart`](Lib.PadicHodge.md#libpadichodgewachkisinkummerchart)

**Used by**  [`Lib.PadicHodge.WachKisin.CrystallinePeriodMatrix`](Lib.PadicHodge.md#libpadichodgewachkisincrystallineperiodmatrix), [`Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology`](Lib.PadicComparison.md#libpadiccomparisoncrystallinefrobeniuscrystallinecohomology), [`Lib.Cyclotomic.Kolyvagin.ComponentBound`](Lib.Cyclotomic.md#libcyclotomickolyvagincomponentbound)

## Lib.PadicHodge.WachKisin.PeriodMatrixFrame

[Source](../../GRH/src/Lib/PadicHodge/WachKisin/PeriodMatrixFrame.lean) · 118 lines in the indexed edition

```text
Known result: Kisin lattice (Breuil–Kisin module) of a crystalline lattice. This file proves
only the existence of a free lattice of finite height inside A_inf that spans the crystalline
periods, and no equivalence of categories. The proof is direct, by linear retractions onto the
Breuil–Kisin ring, without slope theory or étale φ-modules. Source: M. Kisin, Crystalline
representations and F-crystals, Progr. Math. 253 (2006), 459–496; Bhatt–Morrow–Scholze, Integral
p-adic Hodge theory, Publ. IHÉS 128 (2018), 4.26–4.34; Cais–Liu, On F-crystalline representations,
Doc. Math. 21 (2016).

General lemmas of linear algebra and matrices (textbook or folklore).

This file: Existence of a finite-height Kisin frame in A_inf for a crystalline period matrix.
```

**Imports**  [`Lib.PadicHodge.WachKisin.PeriodMatrixBasis`](Lib.PadicHodge.md#libpadichodgewachkisinperiodmatrixbasis)

**Used by**  [`Lib.PadicHodge.WachKisin.CrystallinePeriodMatrix`](Lib.PadicHodge.md#libpadichodgewachkisincrystallineperiodmatrix)

## Lib.PadicHodge.PeriodRings.FundamentalKernel

[Source](../../GRH/src/Lib/PadicHodge/PeriodRings/FundamentalKernel.lean) · 35 lines in the indexed edition

```text
Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
Lib.PadicHodge.PeriodRings.BdR).

This file: Kernel of the fundamental exact sequence for B_max; pole bound by powers of μ.
```

**Imports**  [`Lib.PadicHodge.TateSen.DeRhamFiltration`](Lib.PadicHodge.md#libpadichodgetatesenderhamfiltration)

**Used by**  [`Lib.PadicHodge.WachKisin.CrystallinePeriodMatrix`](Lib.PadicHodge.md#libpadichodgewachkisincrystallineperiodmatrix)

## Lib.PadicHodge.BlochKato.CocycleContinuity

[Source](../../GRH/src/Lib/PadicHodge/BlochKato/CocycleContinuity.lean) · 78 lines in the indexed edition

```text
Part of: Bloch–Kato finite local condition: rank formula and size of its annihilator (known
result; see Lib.PadicHodge.BlochKato.BlochKato).

This file: Filtered de Rham frame; extensions by crystalline cocycles are admissible; such cocycles
are continuous.
```

**Imports**  [`Lib.PadicHodge.Crystalline.Jumps`](Lib.PadicHodge.md#libpadichodgecrystallinejumps)

**Used by**  [`Lib.PadicHodge.WachKisin.CrystallinePeriodMatrix`](Lib.PadicHodge.md#libpadichodgewachkisincrystallineperiodmatrix)

## Lib.PadicHodge.WachKisin.CrystallinePeriodMatrix

[Source](../../GRH/src/Lib/PadicHodge/WachKisin/CrystallinePeriodMatrix.lean) · 81 lines in the indexed edition

```text
Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

This file: Period matrix of a crystalline lattice with Frobenius matrix and Hodge basis.
```

**Imports**  [`Lib.PadicHodge.Crystalline.RegularityFrobenius`](Lib.PadicHodge.md#libpadichodgecrystallineregularityfrobenius), [`Lib.PadicHodge.WachKisin.PeriodMatrixFrame`](Lib.PadicHodge.md#libpadichodgewachkisinperiodmatrixframe), [`Lib.PadicHodge.PeriodRings.FundamentalKernel`](Lib.PadicHodge.md#libpadichodgeperiodringsfundamentalkernel), [`Lib.PadicHodge.BlochKato.CocycleContinuity`](Lib.PadicHodge.md#libpadichodgeblochkatococyclecontinuity)

**Used by**  [`Lib.PadicHodge.Comparison.CrystallineLimit`](Lib.PadicHodge.md#libpadichodgecomparisoncrystallinelimit)

## Lib.PadicHodge.Comparison.CrystallineLimit

[Source](../../GRH/src/Lib/PadicHodge/Comparison/CrystallineLimit.lean) · 325 lines in the indexed edition

```text
Dwork's trick, as an integral crystalline comparison with a uniform denominator. The statement
here is integral over A_max. It uses one multiplier, invertible in B_max, that depends only on the
field and the range of weights, and not on the lattice or its rank. Source: M. Kisin, Crystalline
representations and F-crystals, Progr. Math. 253 (2006), Lemma 1.2.6; M. Kisin, Potentially
semi-stable deformation rings, JAMS 21 (2008), Lemma 2.2; B. Bhatt, P. Scholze, Prismatic F-crystals
and crystalline Galois representations (2023), proofs of Prop. 5.3 and Thm 7.9.

Part of: Limits of crystalline representations with bounded weights are crystalline (known result;
see Lib.PadicHodge.Limit.LocalLimit).

This file: Dwork's trick: after Frobenius the frame is constant basis times unit over A_max. Uniform
denominator for the integral crystalline comparison over A_max, independent of rank. Limit of
crystalline representations of bounded weights is crystalline (Liu), group-ring form.
```

**Imports**  [`Lib.PadicHodge.WachKisin.CrystallinePeriodMatrix`](Lib.PadicHodge.md#libpadichodgewachkisincrystallineperiodmatrix)

**Used by**  [`Lib.PadicHodge.Limit.HodgeTateProjectors`](Lib.PadicHodge.md#libpadichodgelimithodgetateprojectors), [`Lib.Shimura.Eigenspace.EigenQuotient`](Lib.Shimura.md#libshimuraeigenspaceeigenquotient)

## Lib.PadicHodge.Limit.HodgeTateProjectors

[Source](../../GRH/src/Lib/PadicHodge/Limit/HodgeTateProjectors.lean) · 145 lines in the indexed edition

```text
Part of: Limits of crystalline representations with bounded weights are crystalline (known
result; see Lib.PadicHodge.Limit.LocalLimit).

Part of: Bloch–Kato finite local condition: rank formula and size of its annihilator (known result;
see Lib.PadicHodge.BlochKato.BlochKato).

This file: Crystalline cocycles modulo p^m: continuity, kernel of reduction, stability under
corestriction. Hodge–Tate projectors of crystalline lattices with bounded weights have rank-free
bounded denominators.
```

**Imports**  [`Lib.PadicHodge.Comparison.CrystallineLimit`](Lib.PadicHodge.md#libpadichodgecomparisoncrystallinelimit)

**Used by**  [`Lib.PadicHodge.Limit.LocalLimit`](Lib.PadicHodge.md#libpadichodgelimitlocallimit), [`Lib.PadicHodge.Herr.GaloisLattices`](Lib.PadicHodge.md#libpadichodgeherrgaloislattices)

## Lib.PadicHodge.Limit.LocalLimit

[Source](../../GRH/src/Lib/PadicHodge/Limit/LocalLimit.lean) · 107 lines in the indexed edition

```text
Limits of crystalline representations with bounded weights are crystalline. The hypothesis here
is a uniform limit of traces with unbounded coefficients and ranks, and crystallinity is Liu's
theorem for the image of the group ring. Limit formulas for weight multiplicities and killing
polynomials are also proved. Source: T. Liu, Torsion p-adic Galois representations and a conjecture
of Fontaine, Ann. Sci. ENS 40 (2007) 633–674; L. Berger, Limites de représentations cristallines,
Compositio Math. 140 (2004) 1473–1498; for the passage from traces to the image of the group ring P.
Wake, C. Wang-Erickson, Deformation conditions for pseudorepresentations, Forum Math. Sigma 7
(2019).

This file: Uniform limits of traces keep crystallinity, Hodge-Tate weights and killing
polynomials.
```

**Imports**  [`Lib.PadicHodge.Limit.HodgeTateProjectors`](Lib.PadicHodge.md#libpadichodgelimithodgetateprojectors)

**Used by**  [`Lib.PadicHodge.Crystalline.GoodCriterion`](Lib.PadicHodge.md#libpadichodgecrystallinegoodcriterion)

## Lib.PadicHodge.Crystalline.GoodCriterion

[Source](../../GRH/src/Lib/PadicHodge/Crystalline/GoodCriterion.lean) · 52 lines in the indexed edition

```text
Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius
(known result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).

This file: Potentially crystalline with inertia acting trivially on D_pcris implies crystalline.
Crystalline iff potentially crystalline with trivial inertia action; a multiple of a killing
polynomial kills.
```

**Imports**  [`Lib.PadicHodge.Limit.LocalLimit`](Lib.PadicHodge.md#libpadichodgelimitlocallimit)

**Used by**  [`Lib.PadicHodge.Characters.UnramifiedPeriods`](Lib.PadicHodge.md#libpadichodgecharactersunramifiedperiods), [`New.Lift.ExponentTheorems`](New.Lift.md#newliftexponenttheorems)

## Lib.PadicHodge.Characters.UnramifiedPeriods

[Source](../../GRH/src/Lib/PadicHodge/Characters/UnramifiedPeriods.lean) · 185 lines in the indexed edition

```text
Part of: Characters with finite image on inertia are potentially crystalline of weight 0 (known
result; see Lib.PadicHodge.Characters.LocalCharacters).

Set-up used by: Characters with finite image on inertia are potentially crystalline of weight 0.

This file: Algebra lemma: killing polynomials in all positive degrees give one in degree zero.
Finite type, weights, killing polynomials pass to retracts and along open embeddings. Twisting by a
character keeps goodness, shifts weights, rescales killing polynomials. Potentially unramified
characters are potentially crystalline, with jumps and Frobenius; Lang for GL_1.
```

**Imports**  [`Lib.GaloisRep.Pseudocharacter.FibreSum`](Lib.GaloisRep.md#libgaloisreppseudocharacterfibresum), [`Lib.PadicHodge.Crystalline.GoodCriterion`](Lib.PadicHodge.md#libpadichodgecrystallinegoodcriterion)

**Used by**  [`Lib.PadicHodge.Characters.LocalCharacters`](Lib.PadicHodge.md#libpadichodgecharacterslocalcharacters)

## Lib.PadicHodge.Characters.LocalCharacters

[Source](../../GRH/src/Lib/PadicHodge/Characters/LocalCharacters.lean) · 73 lines in the indexed edition

```text
Known result: Characters with finite image on inertia are potentially crystalline of weight 0.
This file treats only the potentially unramified case of the theorem on locally algebraic
characters, with the jumps and the action of Weil elements. The period is a solution of Lang's
equation for GL_1 in A_inf with coefficients, and no Lubin–Tate theory is used. Source: B. Conrad,
Lifting global representations with local properties (preprint 2011), Appendix B; J.-P. Serre,
Abelian l-adic representations (1968), III, Appendix.

This file: Local behaviour of l-adic avatars and of characters with finite inertia image.
```

**Imports**  [`Lib.ClassField.Global.Avatars`](Lib.ClassField.md#libclassfieldglobalavatars), [`Lib.ClassField.HeckeL.AutCharLFunction`](Lib.ClassField.md#libclassfieldheckelautcharlfunction), [`Lib.PadicHodge.Characters.UnramifiedPeriods`](Lib.PadicHodge.md#libpadichodgecharactersunramifiedperiods)

**Used by**  [`Lib.GaloisRep.Division.MultiplicityFreeSum`](Lib.GaloisRep.md#libgaloisrepdivisionmultiplicityfreesum), [`Lib.GaloisRep.Main.AttachedDeterminant`](Lib.GaloisRep.md#libgaloisrepmainattacheddeterminant)

## Lib.PadicHodge.WachKisin.DeRhamValues

[Source](../../GRH/src/Lib/PadicHodge/WachKisin/DeRhamValues.lean) · 107 lines in the indexed edition

```text
Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

This file: Value fields in B_dR, filtration lemmas, S-linear retractions preserve B_dR^+
relations.
```

**Imports**  [`Lib.PadicHodge.WachKisin.KummerChart`](Lib.PadicHodge.md#libpadichodgewachkisinkummerchart)

**Used by**  [`Lib.PadicHodge.WachGamma.KisinModuleDefs`](Lib.PadicHodge.md#libpadichodgewachgammakisinmoduledefs)

## Lib.PadicHodge.Herr.GaloisLattices

[Source](../../GRH/src/Lib/PadicHodge/Herr/GaloisLattices.lean) · 91 lines in the indexed edition

```text
Part of: Artin–Schreier–Witt resolution over the tilt (known result; see
Lib.PadicHodge.WachGamma.KisinModuleDefs).

Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius (known
result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).

Set-up used by: Artin–Schreier–Witt resolution over the tilt.
```

**Imports**  [`Lib.PadicHodge.Limit.HodgeTateProjectors`](Lib.PadicHodge.md#libpadichodgelimithodgetateprojectors)

**Used by**  [`Lib.PadicHodge.WachGamma.KisinModuleDefs`](Lib.PadicHodge.md#libpadichodgewachgammakisinmoduledefs)

## Lib.PadicHodge.WachGamma.KisinModuleDefs

[Source](../../GRH/src/Lib/PadicHodge/WachGamma/KisinModuleDefs.lean) · 290 lines in the indexed edition

```text
Known result: the Artin–Schreier–Witt resolution over the tilt. This file treats only the φ−1
step of Herr's complex, on Witt vectors of the tilt of C_p modulo p^m, and not the Γ-step. Source:
L. Herr, Sur la cohomologie galoisienne des corps p-adiques, Bull. SMF 126 (1998) 563–600.

Part of: Kisin modules: Galois action trivial modulo the variable, Hodge–Tate weights read off
(known result; see Lib.PadicHodge.WachGamma.Letters).

Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

Artin–Schreier–Witt: φ-1 onto on W(C♭)⊗Z/p^m(1);
φd − d ∈ W(m♭) forces d ∈ Z/p^m(1) + W(m♭); continuity. Kisin module of a
lattice inside A_inf, invariant forms, decomposition by unramified embeddings.
```

**Imports**  [`Lib.PadicHodge.WachKisin.DeRhamValues`](Lib.PadicHodge.md#libpadichodgewachkisinderhamvalues), [`Lib.PadicHodge.Herr.GaloisLattices`](Lib.PadicHodge.md#libpadichodgeherrgaloislattices)

**Used by**  [`Lib.PadicHodge.Crystalline.PairingDefs`](Lib.PadicHodge.md#libpadichodgecrystallinepairingdefs), [`Lib.PadicHodge.WachGamma.Letters`](Lib.PadicHodge.md#libpadichodgewachgammaletters)

## Lib.PadicHodge.Crystalline.PairingDefs

[Source](../../GRH/src/Lib/PadicHodge/Crystalline/PairingDefs.lean) · 80 lines in the indexed edition

```text
Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius
(known result; see Lib.PadicHodge.Crystalline.RegularityFrobenius).
```

**Imports**  [`Lib.PadicHodge.WachGamma.KisinModuleDefs`](Lib.PadicHodge.md#libpadichodgewachgammakisinmoduledefs)

**Used by**  [`Lib.PadicHodge.BlochKato.BlochKato`](Lib.PadicHodge.md#libpadichodgeblochkatoblochkato)

## Lib.PadicHodge.BlochKato.BlochKato

[Source](../../GRH/src/Lib/PadicHodge/BlochKato/BlochKato.lean) · 127 lines in the indexed edition

```text
Known result: The rank formula for the Bloch–Kato finite local condition and the size of its
annihilator. The result is stated on cocycles of a lattice in a potentially crystalline
representation, and the rank is counted from the fundamental exact sequence. Of the duality, only
the count of orders modulo p^m is proved. Source: S. Bloch, K. Kato, L-functions and Tamagawa
numbers of motives, Grothendieck Festschrift I (1990), Prop. 3.8, Cor. 3.8.4; J. Bellaïche, An
introduction to the conjecture of Bloch and Kato, Clay Summer School notes (2009), Prop. 2.8, Thm
2.1.

This file: Bloch–Kato rank formula for crystalline cocycles; positive weights and cyclotomic twists
as consequences.
```

**Imports**  [`Lib.PadicHodge.Crystalline.PairingDefs`](Lib.PadicHodge.md#libpadichodgecrystallinepairingdefs)

**Used by**  [`New.Lift.CupProductBound`](New.Lift.md#newliftcupproductbound), [`Lib.ClassField.LocalDuality.CrystallineDuality`](Lib.ClassField.md#libclassfieldlocaldualitycrystallineduality)

## Lib.PadicHodge.WachGamma.Letters

[Source](../../GRH/src/Lib/PadicHodge/WachGamma/Letters.lean) · 176 lines in the indexed edition

```text
Kisin modules, with the Galois action trivial modulo the variable and the Hodge–Tate weights
read off. This is the analogue, for the Kisin module of one Kummer chart inside A_inf, of the known
statements on Wach modules. It is stated per unramified embedding of the coefficients, and for the
weights it gives only upper bounds by the multiplicity of each jump. Source: L. Berger, Limites de
représentations cristallines, Compositio Math. 140 (2004), 1473–1498, §III; N. Wach, Représentations
p-adiques potentiellement cristallines, Bull. SMF 124 (1996), 375–400.

Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

This file: Functoriality of Kisin modules, projectors to embeddings, pole orders of invariant
forms.
```

**Imports**  [`Lib.PadicHodge.WachGamma.KisinModuleDefs`](Lib.PadicHodge.md#libpadichodgewachgammakisinmoduledefs)

**Used by**  [`Lib.PadicHodge.WachKisin.FrameTheorem`](Lib.PadicHodge.md#libpadichodgewachkisinframetheorem)

## Lib.PadicHodge.WachKisin.FrameTheorem

[Source](../../GRH/src/Lib/PadicHodge/WachKisin/FrameTheorem.lean) · 158 lines in the indexed edition

```text
Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

This file: Kisin module of a crystalline lattice: frame, finite height, divisibility tests,
spanning by nearly invariant vectors.
```

**Imports**  [`Lib.PadicHodge.WachGamma.Letters`](Lib.PadicHodge.md#libpadichodgewachgammaletters)

**Used by**  [`Lib.PadicHodge.WachGamma.GaloisOnFrames`](Lib.PadicHodge.md#libpadichodgewachgammagaloisonframes)

## Lib.PadicHodge.WachGamma.GaloisOnFrames

[Source](../../GRH/src/Lib/PadicHodge/WachGamma/GaloisOnFrames.lean) · 31 lines in the indexed edition

```text
Part of: Kisin modules: Galois action trivial modulo the variable, Hodge–Tate weights read off
(known result; see Lib.PadicHodge.WachGamma.Letters).

This file: Galois stability of the Kisin lattice; congruence step towards triviality modulo the
variable.
```

**Imports**  [`Lib.PadicHodge.WachKisin.FrameTheorem`](Lib.PadicHodge.md#libpadichodgewachkisinframetheorem)

**Used by**  [`New.Lift.ExponentLattices`](New.Lift.md#newliftexponentlattices)
