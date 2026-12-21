# New.RealPlace

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## New.RealPlace.FrameNorm

[Source](../../GRH/src/New/RealPlace/FrameNorm.lean) · 124 lines in the indexed edition

```text
Set-up for this proof: size bookkeeping for the data of this proof.

This file: Basic properties of frame vectors and the size function modulo the Bessel subgroup. Norm
bounds for unitary elements from bounded frames and bounded dual frames.
```

**Imports**  [`New.Filling.BesselSystem`](New.Filling.md#newfillingbesselsystem)

**Used by**  [`New.Filling.NearTerms`](New.Filling.md#newfillingnearterms), [`New.RealPlace.GramSectionBounds`](New.RealPlace.md#newrealplacegramsectionbounds)

## New.RealPlace.GramSectionBounds

[Source](../../GRH/src/New/RealPlace/GramSectionBounds.lean) · 110 lines in the indexed edition

```text
Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Definition of open-cell section, its domain, differentiability, norm and derivative
bounds.
```

**Imports**  [`Lib.General.Analysis.HolomorphicIntegral`](Lib.General.md#libgeneralanalysisholomorphicintegral), [`New.RealPlace.FrameNorm`](New.RealPlace.md#newrealplaceframenorm)

**Used by**  [`New.RealPlace.GramSection`](New.RealPlace.md#newrealplacegramsection)

## New.RealPlace.GramSection

[Source](../../GRH/src/New/RealPlace/GramSection.lean) · 78 lines in the indexed edition

```text
Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Explicit section is unitary and represents every double coset of the open cell.
```

**Imports**  [`New.RealPlace.GramSectionBounds`](New.RealPlace.md#newrealplacegramsectionbounds)

**Used by**  [`New.RealPlace.CellNeighbourhood`](New.RealPlace.md#newrealplacecellneighbourhood)

## New.RealPlace.CellNeighbourhood

[Source](../../GRH/src/New/RealPlace/CellNeighbourhood.lean) · 162 lines in the indexed edition

```text
Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Jacobian and injectivity of the open-cell double coset chart of U(p,q). Explicit
perturbation bounds for determinant, inverse and discriminant near an open-cell matrix.
```

**Imports**  [`Lib.DiscreteSeries.Bessel.BesselNormInvariance`](Lib.DiscreteSeries.md#libdiscreteseriesbesselbesselnorminvariance), [`New.RealPlace.GramSection`](New.RealPlace.md#newrealplacegramsection)

**Used by**  [`New.RealPlace.BesselOrthonormal`](New.RealPlace.md#newrealplacebesselorthonormal)

## New.RealPlace.BesselOrthonormal

[Source](../../GRH/src/New/RealPlace/BesselOrthonormal.lean) · 26 lines in the indexed edition

```text
This file: the coordinates of the full function of a Bessel system are orthonormal.
```

**Imports**  [`Lib.DiscreteSeries.Bessel.RealMeasures`](Lib.DiscreteSeries.md#libdiscreteseriesbesselrealmeasures), [`New.RealPlace.CellNeighbourhood`](New.RealPlace.md#newrealplacecellneighbourhood)

**Used by**  [`New.RealPlace.SobolevCell`](New.RealPlace.md#newrealplacesobolevcell), [`New.Filling.UnipotentCovolume`](New.Filling.md#newfillingunipotentcovolume), [`New.DiscreteSeries.BesselExistence`](New.DiscreteSeries.md#newdiscreteseriesbesselexistence)

## New.RealPlace.SobolevCell

[Source](../../GRH/src/New/RealPlace/SobolevCell.lean) · 129 lines in the indexed edition

```text
Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Lower bound for Haar integral via open-cell double coset chart, explicit constant.
Unfolding bound over the Bessel unipotent group when frame entries stay bounded. Schur's bound read
at one section point, via Sobolev chain in derivative words.
```

**Imports**  [`New.RealPlace.BesselOrthonormal`](New.RealPlace.md#newrealplacebesselorthonormal)

**Used by**  [`New.RealPlace.OpenCellBound`](New.RealPlace.md#newrealplaceopencellbound), [`New.RealPlace.ComplexGauge`](New.RealPlace.md#newrealplacecomplexgauge)

## New.RealPlace.OpenCellBound

[Source](../../GRH/src/New/RealPlace/OpenCellBound.lean) · 97 lines in the indexed edition

```text
Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Mean-square bound for Bessel integrals on the open cell.
```

**Imports**  [`New.Filling.StableCells`](New.Filling.md#newfillingstablecells), [`New.RealPlace.SobolevCell`](New.RealPlace.md#newrealplacesobolevcell)

**Used by**  [`New.Filling.BlockBound`](New.Filling.md#newfillingblockbound), [`New.RealPlace.BesselCut`](New.RealPlace.md#newrealplacebesselcut)

## New.RealPlace.VolumeKernel

[Source](../../GRH/src/New/RealPlace/VolumeKernel.lean) · 236 lines in the indexed edition

```text
Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Frames with equal Gram block and congruent middle parts are lattice translates. Volume
weight for the Schur test, dominated by a kernel with Hua-type integral bound.
```

**Imports**  [`New.Filling.LinkPairing`](New.Filling.md#newfillinglinkpairing)

**Used by**  [`New.Filling.SchurTest`](New.Filling.md#newfillingschurtest)

## New.RealPlace.Size

[Source](../../GRH/src/New/RealPlace/Size.lean) · 170 lines in the indexed edition

```text
Part of: Tower method: pairings of kernels bounded floor by floor (see
New.RealPlace.LocalTheorem).

This file: Size filtrations; size bounds for minors, heads and group elements near two frames.
Q_j is `Shape.Form.unitriGroup`, 𝒩_{<j} is `Shape.Form.unipotentBelow`, w_p is `weylElem`.
```

**Imports**  [`Lib.DiscreteSeries.Bruhat.FloorGroups`](Lib.DiscreteSeries.md#libdiscreteseriesbruhatfloorgroups)

**Used by**  [`New.RealPlace.LevelGauge`](New.RealPlace.md#newrealplacelevelgauge)

## New.RealPlace.LevelGauge

[Source](../../GRH/src/New/RealPlace/LevelGauge.lean) · 299 lines in the indexed edition

```text
Set-up for this proof: general results applied to the objects of this proof.

Part of: Tower method: pairings of kernels bounded floor by floor (see New.RealPlace.LocalTheorem).

This file: Invariant measure as a tower of big cells; definitions of level, gauge, weights,
pairing kernels.

Letters: H_l is `Shape.Form.GT`, Q_l is `Shape.Form.unitriGroup`, 𝒩_{<l} is
`Shape.Form.unipotentBelow`, η_l is `Place.heisenbergMeasure`, w_p is `weylElem`, f is the frame
(e₁, …, e_ϱ, z); the module md, the character ψ and the Plancherel constant c are fields of
`Place`.
```

**Imports**  [`New.RealPlace.Size`](New.RealPlace.md#newrealplacesize), [`Lib.DiscreteSeries.Bruhat.BigCell`](Lib.DiscreteSeries.md#libdiscreteseriesbruhatbigcell)

**Used by**  [`New.RealPlace.FlatCharts`](New.RealPlace.md#newrealplaceflatcharts), [`New.RealPlace.ComplexGauge`](New.RealPlace.md#newrealplacecomplexgauge)

## New.RealPlace.FlatCharts

[Source](../../GRH/src/New/RealPlace/FlatCharts.lean) · 231 lines in the indexed edition

```text
Part of: Tower method: pairings of kernels bounded floor by floor (see
New.RealPlace.LocalTheorem).

This file: Gauge estimates: flat charts, fibre masses, nearness, supports and weights on floors.
```

**Imports**  [`New.RealPlace.LevelGauge`](New.RealPlace.md#newrealplacelevelgauge)

**Used by**  [`New.RealPlace.FloorKernels`](New.RealPlace.md#newrealplacefloorkernels)

## New.RealPlace.FloorKernels

[Source](../../GRH/src/New/RealPlace/FloorKernels.lean) · 96 lines in the indexed edition

```text
Part of: Tower method: pairings of kernels bounded floor by floor (see
New.RealPlace.LocalTheorem).

This file: Laws of floor kernels; pairing on one floor is integral of next floor's pairings.
```

**Imports**  [`Lib.DiscreteSeries.CuspKernel.CircleMean`](Lib.DiscreteSeries.md#libdiscreteseriescuspkernelcirclemean), [`New.RealPlace.FlatCharts`](New.RealPlace.md#newrealplaceflatcharts)

**Used by**  [`New.RealPlace.WeightPlancherel`](New.RealPlace.md#newrealplaceweightplancherel)

## New.RealPlace.WeightPlancherel

[Source](../../GRH/src/New/RealPlace/WeightPlancherel.lean) · 217 lines in the indexed edition

```text
Part of: Tower method: pairings of kernels bounded floor by floor (see
New.RealPlace.LocalTheorem).

This file: Three weight integrals and sliced Plancherel bounds on quadrics and Heisenberg
radicals.
```

**Imports**  [`New.RealPlace.FloorKernels`](New.RealPlace.md#newrealplacefloorkernels)

**Used by**  [`New.RealPlace.LocalTheorem`](New.RealPlace.md#newrealplacelocaltheorem), [`New.Filling.StandardLevel`](New.Filling.md#newfillingstandardlevel)

## New.RealPlace.LocalTheorem

[Source](../../GRH/src/New/RealPlace/LocalTheorem.lean) · 446 lines in the indexed edition

```text
Tower method, with pairings of kernels bounded floor by floor. In a tower of subgroups with
measures, at a complex place or a product of finite places, a pairing of two equivariant kernels on
one floor is an integral of pairings on the next, weighted Cauchy–Schwarz and Plancherel bound it by
L² norms, and one proof gives the frequency bounds at both kinds of place. Kloosterman integrals by
induction on rank, low-rank orbital bounds, Parseval and Schur weights are known. Related work:
Jacquet, Smooth transfer of Kloosterman integrals, 2003; Michel–Ramakrishnan–Yang, Bessel periods on
U(2,1)×U(1,1), 2023; Miao, Bessel functions and Kloosterman integrals on GL(n), 2024.

This file: Local theorem: weighted bounds for pairings of cut Bessel kernels, descent between
floors.

Letters as in New.RealPlace.LevelGauge; fl_l is `Level.floorModulus`, 𝖬 is `Level.groupMeasure`,
𝗆_j is `Level.stackMeasure` 0 j, Z is `Shape.Form.frameGram`, Λ is `Gauge.Λ`, a head is
`Size.IsHead`, a position is a point of `Level.positions`.
```

**Imports**  [`New.RealPlace.WeightPlancherel`](New.RealPlace.md#newrealplaceweightplancherel), [`New.Filling.BesselSystem`](New.Filling.md#newfillingbesselsystem)

**Used by**  [`New.Filling.TopFloor`](New.Filling.md#newfillingtopfloor), [`New.RealPlace.ComplexShells`](New.RealPlace.md#newrealplacecomplexshells)

## New.RealPlace.ComplexGauge

[Source](../../GRH/src/New/RealPlace/ComplexGauge.lean) · 211 lines in the indexed edition

```text
Part of: Tower method: pairings of kernels bounded floor by floor (see
New.RealPlace.LocalTheorem).

This file: Tower measure at C is Haar with constant bound; level and gauge at C.
```

**Imports**  [`New.RealPlace.LevelGauge`](New.RealPlace.md#newrealplacelevelgauge), [`Lib.DiscreteSeries.Bruhat.ComplexFloorMeasure`](Lib.DiscreteSeries.md#libdiscreteseriesbruhatcomplexfloormeasure), [`New.Filling.StableCells`](New.Filling.md#newfillingstablecells), [`New.RealPlace.SobolevCell`](New.RealPlace.md#newrealplacesobolevcell)

**Used by**  [`New.RealPlace.ComplexShells`](New.RealPlace.md#newrealplacecomplexshells)

## New.RealPlace.ComplexShells

[Source](../../GRH/src/New/RealPlace/ComplexShells.lean) · 141 lines in the indexed edition

```text
Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Summing the local theorem over shells at C; explicit band bound for forms.
```

**Imports**  [`New.RealPlace.LocalTheorem`](New.RealPlace.md#newrealplacelocaltheorem), [`New.RealPlace.ComplexGauge`](New.RealPlace.md#newrealplacecomplexgauge)

**Used by**  [`New.RealPlace.BandLimits`](New.RealPlace.md#newrealplacebandlimits)

## New.RealPlace.BandLimits

[Source](../../GRH/src/New/RealPlace/BandLimits.lean) · 327 lines in the indexed edition

```text
Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Band limits and energy bound for cut Bessel function at a real place.
```

**Imports**  [`New.RealPlace.ComplexShells`](New.RealPlace.md#newrealplacecomplexshells)

**Used by**  [`New.Filling.FillingData`](New.Filling.md#newfillingfillingdata)

## New.RealPlace.BesselCut

[Source](../../GRH/src/New/RealPlace/BesselCut.lean) · 147 lines in the indexed edition

```text
Normalise a real-place Bessel function and cut it off. A Bessel function at a real place, an
average of a discrete series coefficient that is large at one point, inherits the coefficient's
decay, and normalising it and multiplying by a scalar cut-off gives a continuous approximant, close
in L² and compactly supported modulo the unipotent group, with an explicit tail bound. Averages of
integrable discrete series coefficients over a unipotent group and their decay are known, and the
normalisation and scalar cut-off with a tail bound are standard. Related work: Muić, Fourier
coefficients of automorphic forms and integrable discrete series, 2015; Miličić, Asymptotic behavior
of matrix coefficients of the discrete series, 1977; Wallach, Real Reductive Groups II, 1992.

Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).
```

**Imports**  [`New.DiscreteSeries.BesselExistence`](New.DiscreteSeries.md#newdiscreteseriesbesselexistence), [`New.RealPlace.OpenCellBound`](New.RealPlace.md#newrealplaceopencellbound)

**Used by**  [`New.Filling.FillingData`](New.Filling.md#newfillingfillingdata)
