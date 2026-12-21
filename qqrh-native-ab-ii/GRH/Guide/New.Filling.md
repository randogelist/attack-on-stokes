# New.Filling

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## New.Filling.EichlerFlag

[Source](../../GRH/src/New/Filling/EichlerFlag.lean) · 172 lines in the indexed edition

```text
Part of: Positive kernels and a sieve losing almost nothing (see New.Filling.GlobalSieve).

This file: Link of two frames, Gram discriminant g(γ); basis of the marked unimodular lattice.
Abstract systems of positive kernels: products, semicontinuity, floor-by-floor sieve bound. Eichler
maps along a frame vector lie in the Bessel unipotent group; character value.
```

**Imports**  [`Lib.General.Topology.LocalDefs`](Lib.General.md#libgeneraltopologylocaldefs), [`Lib.DiscreteSeries.Bruhat.BigCell`](Lib.DiscreteSeries.md#libdiscreteseriesbruhatbigcell)

**Used by**  [`New.Filling.BesselSystem`](New.Filling.md#newfillingbesselsystem), [`New.Filling.StandardLevel`](New.Filling.md#newfillingstandardlevel)

## New.Filling.BesselSystem

[Source](../../GRH/src/New/Filling/BesselSystem.lean) · 107 lines in the indexed edition

```text
Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Definition of Bessel systems: band limits, Schur bounds, tail bound; the
constants of the open-cell bound, which is proved in New.RealPlace.OpenCellBound.
```

**Imports**  [`New.Filling.EichlerFlag`](New.Filling.md#newfillingeichlerflag), [`Lib.DiscreteSeries.CuspKernel.BesselSchurBound`](Lib.DiscreteSeries.md#libdiscreteseriescuspkernelbesselschurbound)

**Used by**  [`New.RealPlace.FrameNorm`](New.RealPlace.md#newrealplaceframenorm), [`New.Filling.Setup`](New.Filling.md#newfillingsetup), [`New.RealPlace.LocalTheorem`](New.RealPlace.md#newrealplacelocaltheorem)

## New.Filling.Setup

[Source](../../GRH/src/New/Filling/Setup.lean) · 400 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Letters of this folder: f = (e₁, …, e_ϱ, z) is the frame, Z(γ) = (h(f_j, γf_l)), κ indexes X₀; 𝖴,
𝖴⁰, H, S are
`besselU`, `besselU0`, `besselH`, `besselS`; Gq = 𝖦 = `GRes`; standing hypotheses: `IsAdmissible`.
This file: Data record for filling, size hypotheses, names for groups, terms, amplitudes and
constants.
```

**Imports**  [`New.Filling.BesselSystem`](New.Filling.md#newfillingbesselsystem), [`Lib.Adelic.Transference.MassBasic`](Lib.Adelic.md#libadelictransferencemassbasic)

**Used by**  [`New.Filling.LevelBridge`](New.Filling.md#newfillinglevelbridge)

## New.Filling.LevelBridge

[Source](../../GRH/src/New/Filling/LevelBridge.lean) · 152 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Set-up for this proof: dictionaries between two encodings of the same objects.

This file: Dictionary between rational, finite adelic and real coordinates of the filling record.
Form, level unit, additive character and level group of the record in local terms.
```

**Imports**  [`New.Filling.Setup`](New.Filling.md#newfillingsetup)

**Used by**  [`New.Filling.CrudeBoundDefs`](New.Filling.md#newfillingcrudebounddefs)

## New.Filling.CrudeBoundDefs

[Source](../../GRH/src/New/Filling/CrudeBoundDefs.lean) · 111 lines in the indexed edition

```text
Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

Part of: Agreeing characters force shared vectors up the flag (see New.Filling.BoxPartition).

This file: Chinese remainder lift at level primes; fixers of frame vectors modulo them. Levels,
normal forms, cells, near and congruent terms, boxes and size parameters.
```

**Imports**  [`New.Filling.LevelBridge`](New.Filling.md#newfillinglevelbridge)

**Used by**  [`New.Filling.LatticeChart`](New.Filling.md#newfillinglatticechart), [`New.Filling.StableCells`](New.Filling.md#newfillingstablecells)

## New.Filling.LatticeChart

[Source](../../GRH/src/New/Filling/LatticeChart.lean) · 75 lines in the indexed edition

```text
Set-up for this proof: dictionaries between two encodings of the same objects.

This file: Continuity and norm formulas for the product Bessel function, kernel and amplitudes. H∩K
read as congruence subgroup fixing the mark; class sums as finite sums.
```

**Imports**  [`New.Filling.CrudeBoundDefs`](New.Filling.md#newfillingcrudebounddefs)

**Used by**  [`New.Filling.GramLiouville`](New.Filling.md#newfillinggramliouville), [`New.Seesaw.StandardLatticeLevel`](New.Seesaw.md#newseesawstandardlatticelevel)

## New.Filling.GramLiouville

[Source](../../GRH/src/New/Filling/GramLiouville.lean) · 76 lines in the indexed edition

```text
General lemmas of algebraic number theory (textbook or folklore).

This file: Discriminant of lattice points in a subspace; Liouville inequality for Gram
determinants.
```

**Imports**  [`Lib.General.Algebra.LatticeComplement`](Lib.General.md#libgeneralalgebralatticecomplement), [`New.Filling.LatticeChart`](New.Filling.md#newfillinglatticechart)

**Used by**  [`New.Filling.NearTerms`](New.Filling.md#newfillingnearterms)

## New.Filling.StableCells

[Source](../../GRH/src/New/Filling/StableCells.lean) · 97 lines in the indexed edition

```text
Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Invariance of link, level and discriminant under unipotent groups; link is Lagrangian
(`link`: classes of the pairs (y, γ⁻¹y), y orthogonal to X and γX, X spanned by e₁, …, e_ϱ).
```

**Imports**  [`New.Filling.CrudeBoundDefs`](New.Filling.md#newfillingcrudebounddefs)

**Used by**  [`New.Filling.NearTerms`](New.Filling.md#newfillingnearterms), [`New.RealPlace.OpenCellBound`](New.RealPlace.md#newrealplaceopencellbound), [`New.RealPlace.ComplexGauge`](New.RealPlace.md#newrealplacecomplexgauge)

## New.Filling.NearTerms

[Source](../../GRH/src/New/Filling/NearTerms.lean) · 308 lines in the indexed edition

```text
Lemmas on lattices, strong approximation, freeness and frame data used for near terms.

Known result: Siegel's lemma over number fields (Bombieri–Vaaler). Here it is stated for lattices in
the genus of the standard hermitian lattice over a CM field containing the 5040th roots of unity. A
subspace is cut out by lattice vectors whose norms have product bounded by its discriminant, with a
crude constant in the degree, the codimension and the root discriminant. Source: E. Bombieri, J.
Vaaler, On Siegel's lemma, Invent. Math. 73 (1983).

This file: Siegel's lemma for hermitian lattices; convergence of height zeta function of subspaces.
Unipotent strong approximation, and its use with freeness on the filling data. Norm identity for
frames, integrality and size of minors of near terms, numerics.
```

**Imports**  [`Lib.Shimura.IntegralModel.NeatLevel`](Lib.Shimura.md#libshimuraintegralmodelneatlevel), [`New.RealPlace.FrameNorm`](New.RealPlace.md#newrealplaceframenorm), [`New.Filling.GramLiouville`](New.Filling.md#newfillinggramliouville), [`New.Filling.StableCells`](New.Filling.md#newfillingstablecells)

**Used by**  [`New.Filling.BoxPartition`](New.Filling.md#newfillingboxpartition), [`New.Filling.GlobalSieve`](New.Filling.md#newfillingglobalsieve)

## New.Filling.BoxPartition

[Source](../../GRH/src/New/Filling/BoxPartition.lean) · 540 lines in the indexed edition

```text
Agreeing characters force shared vectors up the flag. For a rational element under which the
Poincaré series' unipotent character agrees with its conjugate, a vector shared by the standard
frame and its image forces a normal form, and primes over g modulo which the frames meet divide a
two-by-two determinant of pairings, which sorts the terms of the unfolded second moment. Sorting
relevant double cosets by compatibility of unipotent characters is standard, also for Bessel
subgroups. Related work: Friedberg, Poincaré series for GL(n), 1987; Y. Liu, Relative trace formulae
toward Bessel and Fourier–Jacobi periods, 2014; Furusawa–Shalika, Central critical values of degree
four L-functions for GSp(4), Mem. AMS 782, 2003.

Set-up for this proof: Incoherent and degenerate pairs are negligible. The second moment of the
Poincaré series expands over pairs of rational elements congruent mod g. Discriminant gains, lattice
counts and a weighted Schur test show that degenerate terms and pairs with different Levi parts are
negligible, and that the rest shrink where frames meet mod g; this isolates the main term. Related
work: Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023; Kowalski–Saha–Tsimerman,
Local spectral equidistribution for Siegel modular forms, 2012; Blomer, Density theorems for GL(n),
2023.

Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Positive form on links, lifts to the lattice, dimension and isotropy of links. Primes
where agreeing frames meet divide a determinant; integral Eichler lifts. Integral Eichler
transformations give elements of the level-g unipotent group of a class. Covering lemmas for
weighted sums; counting bounded integral vectors; index of a scaled lattice. Definitions of indices,
discriminants, gauges and class representatives for the crude bounds. Boxed cutoffs for the
arithmetic unipotent group and packing count of boxed frames.
```

**Imports**  [`Lib.General.LinearAlgebra.PartnerAlgebra`](Lib.General.md#libgenerallinearalgebrapartneralgebra), [`New.Filling.NearTerms`](New.Filling.md#newfillingnearterms)

**Used by**  [`New.Core.ClassCountBound`](New.Core.md#newcoreclasscountbound), [`New.Filling.UnipotentCovolume`](New.Filling.md#newfillingunipotentcovolume), [`New.Filling.LinkPairing`](New.Filling.md#newfillinglinkpairing)

## New.Filling.UnipotentCovolume

[Source](../../GRH/src/New/Filling/UnipotentCovolume.lean) · 105 lines in the indexed edition

```text
Set-up for this proof: size bookkeeping for the data of this proof.

This file: Explicit covolume of the level-g arithmetic unipotent group in scaled real
coordinates.
```

**Imports**  [`Lib.General.NumberTheory.FundamentalDomains`](Lib.General.md#libgeneralnumbertheoryfundamentaldomains), [`New.RealPlace.BesselOrthonormal`](New.RealPlace.md#newrealplacebesselorthonormal), [`New.Filling.BoxPartition`](New.Filling.md#newfillingboxpartition)

**Used by**  [`New.Filling.AmplitudeSums`](New.Filling.md#newfillingamplitudesums)

## New.Filling.AmplitudeSums

[Source](../../GRH/src/New/Filling/AmplitudeSums.lean) · 216 lines in the indexed edition

```text
Part of: Second moment of the Poincaré series with constant one (see New.Filling.Moments).

Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Blocks of the unfolded moment: convergence, cut, weight change, moves, identity term.
```

**Imports**  [`New.Filling.UnipotentCovolume`](New.Filling.md#newfillingunipotentcovolume)

**Used by**  [`New.Filling.SchurTest`](New.Filling.md#newfillingschurtest), [`New.Filling.GlobalToLocal`](New.Filling.md#newfillingglobaltolocal), [`New.Filling.PoincareSeries`](New.Filling.md#newfillingpoincareseries)

## New.Filling.LinkPairing

[Source](../../GRH/src/New/Filling/LinkPairing.lean) · 312 lines in the indexed edition

```text
Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Bordered determinant bounds the discriminant of the lattice of lifts of a link.
Discriminant gain for congruent terms with differing links, via lattices of lifts.
```

**Imports**  [`New.Filling.BoxPartition`](New.Filling.md#newfillingboxpartition)

**Used by**  [`New.RealPlace.VolumeKernel`](New.RealPlace.md#newrealplacevolumekernel)

## New.Filling.SchurTest

[Source](../../GRH/src/New/Filling/SchurTest.lean) · 167 lines in the indexed edition

```text
Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Energy of terms of the second moment; splitting; passage to cut Bessel functions. Size
function of a class of terms; open-cell mass fits under it.
```

**Imports**  [`New.Filling.AmplitudeSums`](New.Filling.md#newfillingamplitudesums), [`New.RealPlace.VolumeKernel`](New.RealPlace.md#newrealplacevolumekernel)

**Used by**  [`New.Filling.ThinClasses`](New.Filling.md#newfillingthinclasses)

## New.Filling.ThinClasses

[Source](../../GRH/src/New/Filling/ThinClasses.lean) · 157 lines in the indexed edition

```text
Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Schur-test bound for total amplitude of a thin double-coset class of terms.
```

**Imports**  [`New.Filling.SchurTest`](New.Filling.md#newfillingschurtest)

**Used by**  [`New.Filling.BlockBound`](New.Filling.md#newfillingblockbound)

## New.Filling.BlockBound

[Source](../../GRH/src/New/Filling/BlockBound.lean) · 389 lines in the indexed edition

```text
Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Sum of inverse discriminant powers over classes and subspaces.
Colouring count of kept near frames weighted by inverse index powers. Weighted count of near
congruent pairs of terms, summed over classes, is bounded. Block amplitude bounded by a sum of sizes
over kept near terms.
```

**Imports**  [`New.RealPlace.OpenCellBound`](New.RealPlace.md#newrealplaceopencellbound), [`New.Filling.ThinClasses`](New.Filling.md#newfillingthinclasses)

**Used by**  [`New.Filling.CrudeEnergy`](New.Filling.md#newfillingcrudeenergy)

## New.Filling.CrudeEnergy

[Source](../../GRH/src/New/Filling/CrudeEnergy.lean) · 180 lines in the indexed edition

```text
Incoherent and degenerate pairs are negligible. The second moment of the Poincaré series expands
over pairs of rational elements congruent mod g, and discriminant gains, lattice counts and a
weighted Schur test isolate the main term by showing that degenerate terms and pairs with different
Levi parts are negligible and that the rest shrink where frames meet mod g. Discarding small cells
and off-diagonal terms of Petersson-type and relative trace formulas by congruences and counts is
known. Related work: Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023;
Kowalski–Saha–Tsimerman, Local spectral equidistribution for Siegel modular forms, 2012; Blomer,
Density theorems for GL(n), 2023.

Part of: Agreeing characters force shared vectors up the flag (see New.Filling.BoxPartition).

This file: Agreeing characters with vanishing discriminant force a level; disagreeing terms
contribute zero. Energy of a stable set: incoherent and degenerate pairs of terms are negligible.
```

**Imports**  [`New.Filling.BlockBound`](New.Filling.md#newfillingblockbound)

**Used by**  [`New.Filling.Moments`](New.Filling.md#newfillingmoments)

## New.Filling.GlobalSieve

[Source](../../GRH/src/New/Filling/GlobalSieve.lean) · 203 lines in the indexed edition

```text
Positive kernels and a sieve losing almost nothing. Systems of positive kernels, of one kind at
real and finite places and with each kernel the integral of the next over a common last entry,
multiply over places, and one-sided Poisson summation, entry by entry, bounds the sum over rational
points losing only a factor near 1, as the second moment's main term requires. Inductive Fourier
transforms of Kloosterman integrals and spectral large sieves losing a constant or X^ε are known.
Related work: Jacquet, Smooth transfer of Kloosterman integrals, 2003; Jacquet, Kloosterman
identities over a quadratic extension, 2004; Blomer–Buttcane, GL(3) Kloosterman sums and the
spectral large sieve, 2015; Deshouillers–Iwaniec, Kloosterman sums and Fourier coefficients of cusp
forms, 1982.

This file: Adelic sieve: one-sided Poisson summation per pivot, frequency sum bound, final sieve
inequality.
```

**Imports**  [`Lib.Adelic.Adeles.FinitePlaceDensity`](Lib.Adelic.md#libadelicadelesfiniteplacedensity), [`New.Filling.NearTerms`](New.Filling.md#newfillingnearterms), [`Lib.Adelic.CuspForms.RealConvolution`](Lib.Adelic.md#libadeliccuspformsrealconvolution)

**Used by**  [`New.Filling.GlobalToLocal`](New.Filling.md#newfillingglobaltolocal)

## New.Filling.StandardLevel

[Source](../../GRH/src/New/Filling/StandardLevel.lean) · 253 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Set-up for this proof: general results applied to the objects of this proof.

Part of: Phase sums are sharply dominated by local Bessel kernels (see New.Filling.Moments).

This file: Finite place carries a level and gauges for the tower method; masses of K.
```

**Imports**  [`New.Filling.EichlerFlag`](New.Filling.md#newfillingeichlerflag), [`New.RealPlace.WeightPlancherel`](New.RealPlace.md#newrealplaceweightplancherel), [`Lib.Adelic.Adeles.FinitePlaceDensity`](Lib.Adelic.md#libadelicadelesfiniteplacedensity)

**Used by**  [`New.Filling.TopFloor`](New.Filling.md#newfillingtopfloor)

## New.Filling.TopFloor

[Source](../../GRH/src/New/Filling/TopFloor.lean) · 590 lines in the indexed edition

```text
Part of: Phase sums are sharply dominated by local Bessel kernels (see New.Filling.Moments).

This file: Finite Bessel function; shell, frequency and bottom-value bounds for its forms. Top
kernel of finite system: local constancy, positivity, packet energy bound, transform.
```

**Imports**  [`New.RealPlace.LocalTheorem`](New.RealPlace.md#newrealplacelocaltheorem), [`New.Filling.StandardLevel`](New.Filling.md#newfillingstandardlevel)

**Used by**  [`New.Filling.GlobalToLocal`](New.Filling.md#newfillingglobaltolocal)

## New.Filling.GlobalToLocal

[Source](../../GRH/src/New/Filling/GlobalToLocal.lean) · 371 lines in the indexed edition

```text
Set-up for this proof: dictionaries between two encodings of the same objects.

Set-up for this proof: general results applied to the objects of this proof.

Part of: Phase sums are sharply dominated by local Bessel kernels (see New.Filling.Moments).

This file: Dictionary between global data and the places in T; phase sums as local integrals.
```

**Imports**  [`New.Filling.GlobalSieve`](New.Filling.md#newfillingglobalsieve), [`New.Filling.TopFloor`](New.Filling.md#newfillingtopfloor), [`New.Filling.AmplitudeSums`](New.Filling.md#newfillingamplitudesums)

**Used by**  [`New.Filling.FixedLines`](New.Filling.md#newfillingfixedlines), [`New.Filling.FillingAdmissible`](New.Filling.md#newfillingfillingadmissible)

## New.Filling.FixedLines

[Source](../../GRH/src/New/Filling/FixedLines.lean) · 140 lines in the indexed edition

```text
Part of: Phase sums are sharply dominated by local Bessel kernels (see New.Filling.Moments).

This file: A group Z between K(g) and K for which `Level.floorZeroForm` Z, divided by the measure of
Z, is smaller than for K by b^(6|κ|) for each given place above q₀ where a frame vector is fixed.
```

**Imports**  [`New.Filling.GlobalToLocal`](New.Filling.md#newfillingglobaltolocal)

**Used by**  [`New.Filling.FiniteSystem`](New.Filling.md#newfillingfinitesystem)

## New.Filling.FiniteSystem

[Source](../../GRH/src/New/Filling/FiniteSystem.lean) · 291 lines in the indexed edition

```text
Part of: Phase sums are sharply dominated by local Bessel kernels (see New.Filling.Moments).

This file: One-sided Siegel formula at T; top kernel dominates phase sums nearly sharply. Finite
places carry a local system with sharp bottom value and frequency bounds.
```

**Imports**  [`New.Filling.FixedLines`](New.Filling.md#newfillingfixedlines), [`Lib.SiegelWeil.OneVector.OneVector`](Lib.SiegelWeil.md#libsiegelweilonevectoronevector)

**Used by**  [`New.Filling.Moments`](New.Filling.md#newfillingmoments)

## New.Filling.Moments

[Source](../../GRH/src/New/Filling/Moments.lean) · 323 lines in the indexed edition

```text
Second moment of the Poincaré series with constant one. For the normalised Poincaré series P on
columns, the mean over level translates s of the squared Hilbert–Schmidt norm of P*sP is at most
nearly (columns)²/(expected rows), bad types carry little of P, and a variance inequality turns this
into large rank of some translate modulo any subspace of the rows. In rank one, Poisson summation on
a product of two Kloosterman sides with a sharp diagonal term is known. Related work: Herman, Beyond
endoscopy for the Rankin–Selberg L-function, 2011; Iwaniec–Li, The orthogonality of Hecke
eigenvalues, 2007; Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023.

Phase sums are sharply dominated by local Bessel kernels. In the unfolded second moment of the
Poincaré series, the summed main terms are dominated by the quadratic form of a positive kernel of
local Bessel (orbital) integrals at a finite set of primes, with a constant near 1. With the sieve
this bounds the main term sharply. Literature: Kloosterman sums as local orbital integrals, normal
forms for Bessel double cosets and Siegel's formula are known. Related work: Jacquet–Ye, Germs of
Kloosterman integrals for GL(3), 1999; Y. Liu, Relative trace formulae toward Bessel and
Fourier–Jacobi periods, 2014; Siegel, Über die analytische Theorie der quadratischen Formen, 1935.

Part of: Translates of the columns fill the rows (see New.Filling.FillingTheorem).

Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Trace of a small central projection on the Bessel-subgroup terms is small. Sharp bound
for the second moment over elements fixing vectors with unit minors. Moment bounds for the Poincaré
series and spread of translates modulo any subspace.
```

**Imports**  [`New.Heights.OneDeterminant`](New.Heights.md#newheightsonedeterminant), [`New.Trace.BadShare`](New.Trace.md#newtracebadshare), [`New.Filling.CrudeEnergy`](New.Filling.md#newfillingcrudeenergy), [`New.Filling.FiniteSystem`](New.Filling.md#newfillingfinitesystem)

**Used by**  [`New.Filling.FillingTheorem`](New.Filling.md#newfillingfillingtheorem)

## New.Filling.PoincareSeries

[Source](../../GRH/src/New/Filling/PoincareSeries.lean) · 191 lines in the indexed edition

```text
Set-up for this proof: dictionaries between two encodings of the same objects.

Also holds known results stated on this proof's data: Poincaré series along a Bessel subgroup,
unfolding; unipotent strong approximation (known result; see Lib.Adelic.Poincare.BesselSubgroup).

This file: Poincaré series from cut-off Bessel function: convergence, being a form, unfolding, inner
products.
```

**Imports**  [`New.DiscreteSeries.BesselExistence`](New.DiscreteSeries.md#newdiscreteseriesbesselexistence), [`New.Filling.AmplitudeSums`](New.Filling.md#newfillingamplitudesums), [`New.Seesaw.GradingsOfY`](New.Seesaw.md#newseesawgradingsofy)

**Used by**  [`New.Filling.ColumnCoords`](New.Filling.md#newfillingcolumncoords)

## New.Filling.ColumnCoords

[Source](../../GRH/src/New/Filling/ColumnCoords.lean) · 50 lines in the indexed edition

```text
Set-up for this proof: dictionaries between two encodings of the same objects.

This file: Dictionary between adelic groups and frame coordinates; columns in orthonormal
coordinates.
```

**Imports**  [`New.Filling.PoincareSeries`](New.Filling.md#newfillingpoincareseries)

**Used by**  [`New.Filling.FillingData`](New.Filling.md#newfillingfillingdata)

## New.Filling.FillingData

[Source](../../GRH/src/New/Filling/FillingData.lean) · 137 lines in the indexed edition

```text
Band limits, energy and open-cell bound for real-place Bessel integrals. At a real place,
integrals of a Bessel function on an indefinite unitary group against its translates have bounded
energy, Fourier transforms decaying beyond a band and a mean-square bound on the open cell, and they
replace Petersson's J-Bessel kernel in showing that few translates almost span the rows. Rank one is
classical and Bessel kernels are studied for GL(n) and GSp(4). Related work: Petersson, Über die
Entwicklungskoeffizienten der automorphen Formen, 1932; NIST DLMF §10.22; Baruch, Bessel
distributions on the open cell, 2001–2004; Comtat et al., Effective Kuznetsov trace formula for
GSp(4), 2025.

This file: A polynomial identity that splits a product of determinants (used in
New.Rows.Separation). Existence of a Bessel
system with tail, Schur and band bounds for the data. Builds the filling record from the global
data, with chosen Bessel systems.
```

**Imports**  [`New.RealPlace.BandLimits`](New.RealPlace.md#newrealplacebandlimits), [`New.RealPlace.BesselCut`](New.RealPlace.md#newrealplacebesselcut), [`New.Exchange.SteepParameters`](New.Exchange.md#newexchangesteepparameters), [`New.Filling.ColumnCoords`](New.Filling.md#newfillingcolumncoords), [`New.Rows.LineCoordinates`](New.Rows.md#newrowslinecoordinates)

**Used by**  [`New.Seesaw.BesselGeneric`](New.Seesaw.md#newseesawbesselgeneric)

## New.Filling.DegreeBounds

[Source](../../GRH/src/New/Filling/DegreeBounds.lean) · 73 lines in the indexed edition

```text
Set-up for this proof: size bookkeeping for the data of this proof.

Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Last step: pairing on the top group is a multiple of the branching restriction. Bounds
on the Bessel degree of the filling and on the number of Bessel coordinates.
```

**Imports**  [`New.Seesaw.BesselGeneric`](New.Seesaw.md#newseesawbesselgeneric)

**Used by**  [`New.Filling.FillingAdmissible`](New.Filling.md#newfillingfillingadmissible), [`New.Rows.Separation`](New.Rows.md#newrowsseparation)

## New.Filling.FillingAdmissible

[Source](../../GRH/src/New/Filling/FillingAdmissible.lean) · 79 lines in the indexed edition

```text
Set-up for this proof: size bookkeeping for the data of this proof.

This file: Index and class counts of columns; the filling data are admissible.
```

**Imports**  [`New.Filling.GlobalToLocal`](New.Filling.md#newfillingglobaltolocal), [`New.Filling.DegreeBounds`](New.Filling.md#newfillingdegreebounds)

**Used by**  [`New.Seesaw.UnfoldingStages`](New.Seesaw.md#newseesawunfoldingstages)

## New.Filling.RowDimension

[Source](../../GRH/src/New/Filling/RowDimension.lean) · 23 lines in the indexed edition

```text
Set-up for this proof: general results applied to the objects of this proof.

This file: Dimension of rows at most group order times degree times mass.
```

**Imports**  [`New.Trace.GoodFormTransfer`](New.Trace.md#newtracegoodformtransfer), [`New.Rows.Separation`](New.Rows.md#newrowsseparation)

**Used by**  [`New.Filling.FillingTheorem`](New.Filling.md#newfillingfillingtheorem), [`New.Selmer.RowsExist`](New.Selmer.md#newselmerrowsexist)

## New.Filling.FillingTheorem

[Source](../../GRH/src/New/Filling/FillingTheorem.lean) · 47 lines in the indexed edition

```text
Translates of the columns fill the rows. For every subspace F of the rows, some level translate of the projected Poincaré series keeps, modulo F, ramified columns of dimension at least nearly ½(1 − dim F/dim rows) times that of all columns, so rows exist and few translates span almost all rows, which gives the basis for the Gram determinant. Spanning by Poincaré series and the link between least second moment and tight frames are known. Related work: Petersson, Über die Entwicklungskoeffizienten der automorphen Formen, 1932; Benedetto–Fickus, Finite normalized tight frames, 2003; Muić, Compactly supported Poincaré series and existence of cusp forms, 2010.
```

**Imports**  [`New.Filling.Moments`](New.Filling.md#newfillingmoments), [`New.Seesaw.UnfoldingStages`](New.Seesaw.md#newseesawunfoldingstages), [`New.Filling.RowDimension`](New.Filling.md#newfillingrowdimension)

**Used by**  [`New.Seesaw.SeesawTheorem`](New.Seesaw.md#newseesawseesawtheorem), [`New.Rows.ComparisonForms`](New.Rows.md#newrowscomparisonforms)
