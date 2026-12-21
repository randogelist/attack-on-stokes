# New.Curve

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## New.Curve.FormalParameter

[Source](../../GRH/src/New/Curve/FormalParameter.lean) · 237 lines in the indexed edition

```text
Normal form of theta series at non-split primes. For p inert or ramified in K, a rescaled
product of CM theta functions is integral wherever the couplings of Frobenius powers of a variable
with its partners vanish modulo the prime, and for inert p it is an integral series times one
exponential with unit couplings; this gives both bounds for jet valuations. Denominators of theta
for one CM curve at inert p, led by degree p+1, are known. Related work: Bannai–Kobayashi, Algebraic
theta functions and Eisenstein–Kronecker numbers (arXiv v1, Thm 4.1), 2006; Bannai–Kobayashi–Yasuda,
Radius of convergence of the p-adic sigma function, 2017; Katz, Divisibilities, congruences, and
Cartier duality, 1981.

This file: Jets of products of torsion translates of theta are integral after scaling. Valuations of
coefficients of log theta: only two degrees keep a denominator. Property: series integral on
substitutions killing the Frobenius couplings. Good formal parameter and three-term normal form of
log theta at non-split primes.
```

**Imports**  [`Lib.General.Algebra.DepthBounds`](Lib.General.md#libgeneralalgebradepthbounds), [`Lib.CM.FormalGroup.FormalHeight`](Lib.CM.md#libcmformalgroupformalheight)

**Used by**  [`New.Curve.ThetaProducts`](New.Curve.md#newcurvethetaproducts), [`New.Curve.KatzDivisibility`](New.Curve.md#newcurvekatzdivisibility)

## New.Curve.PeriodDefs

[Source](../../GRH/src/New/Curve/PeriodDefs.lean) · 48 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: The number s₀, an f-th root of `chiFin`(α)⁻¹, and its absolute value. Names for the
curve, its period and the scale of derivatives.
```

**Imports**  [`New.Data.WeilDataOfE`](New.Data.md#newdataweildataofe), [`Lib.ClassField.HeckeL.AutCharLFunction`](Lib.ClassField.md#libclassfieldheckelautcharlfunction), [`Lib.CM.FormalGroup.FormalHeight`](Lib.CM.md#libcmformalgroupformalheight), [`Lib.Weil.Construction.FockThetaFunctions`](Lib.Weil.md#libweilconstructionfockthetafunctions)

**Used by**  [`New.Curve.ThetaProducts`](New.Curve.md#newcurvethetaproducts), [`New.Curve.TightFrameExists`](New.Curve.md#newcurvetightframeexists)

## New.Curve.ThetaProducts

[Source](../../GRH/src/New/Curve/ThetaProducts.lean) · 140 lines in the indexed edition

```text
Part of: Normal form of theta series at non-split primes (see New.Curve.FormalParameter).

This file: Theta products along tight frames: integral up to one exponential coupling partner
places.
```

**Imports**  [`New.Curve.FormalParameter`](New.Curve.md#newcurveformalparameter), [`New.Curve.PeriodDefs`](New.Curve.md#newcurveperioddefs)

**Used by**  [`New.Curve.ConjugateGenerator`](New.Curve.md#newcurveconjugategenerator)

## New.Curve.TightFrameExists

[Source](../../GRH/src/New/Curve/TightFrameExists.lean) · 146 lines in the indexed edition

```text
Part of: Tight frames and an integral standard theta function (see New.Curve.FrameSections).

This file: For each prime p, tight frames of every large length with a vector v such that every
s₁·conj τ(v) is a p-adic unit, s₁ = `Parameters.periodFactor`.
```

**Imports**  [`New.Curve.PeriodDefs`](New.Curve.md#newcurveperioddefs)

**Used by**  [`New.Curve.FrameSections`](New.Curve.md#newcurveframesections)

## New.Curve.FrameSections

[Source](../../GRH/src/New/Curve/FrameSections.lean) · 115 lines in the indexed edition

```text
Tight frames and an integral standard theta function. The lattice of the standard theta function
has tight frames (substitutes for an orthonormal basis) of every large length, Fourier inversion
relates the function to products of theta functions of the CM curve, the scaled function has
integral torsion values with bounded conjugates, and jet bounds pass to its translates. Eutactic
stars, the isogeny formula for theta functions and integrality via torsion values are known. Related
work: Conway–Sloane, Low-dimensional lattices V, 1989; Finis, Divisibility of anticyclotomic
L-functions and theta functions with CM (Lemma 3.1), 2006; Mumford, On the equations defining
abelian varieties I, 1966.

Set-up for this proof: dictionaries between two encodings of the same objects.

This file: The jet series of a Weil vector is the Taylor series of its theta function. Curve theta
products along tight frames: translates, jets, integral values, relation to the vacuum.
```

**Imports**  [`New.Curve.TightFrameExists`](New.Curve.md#newcurvetightframeexists)

**Used by**  [`New.Curve.ConjugateGenerator`](New.Curve.md#newcurveconjugategenerator)

## New.Curve.ConjugateGenerator

[Source](../../GRH/src/New/Curve/ConjugateGenerator.lean) · 82 lines in the indexed edition

```text
Known results stated on this proof's data: Galois action on CM theta functions and on the finite
Weil representation (known result; see Lib.CM.Reciprocity.SemilinearWeilLaw).

This file: Galois action on translates of a theta product; integral bounded scaled vacuum values.
```

**Imports**  [`New.Curve.ThetaProducts`](New.Curve.md#newcurvethetaproducts), [`New.Curve.FrameSections`](New.Curve.md#newcurveframesections)

**Used by**  [`New.Data.AdmissibleData`](New.Data.md#newdataadmissibledata)

## New.Curve.LiveSum

[Source](../../GRH/src/New/Curve/LiveSum.lean) · 96 lines in the indexed edition

```text
Part of: Divisibility of the chain of theta lifts at each prime (see
New.Columns.LocalStatement).

This file: Names for asked divisibility, gain, loss, short and served primes. Coupling count and
exponent of the jet divisibility theorem; weights of the data. The sum of p^{−e} over e ≥ 1,
e odd or p = d, is
(1/(p−1) − ρ_p)/ω_p for non-split p, ω_p = (1 − (p/d))/2, ρ_p = `nonsplitWeight`.
```

**Imports**  [`New.Data.AdmissibleData`](New.Data.md#newdataadmissibledata)

**Used by**  [`New.Curve.DepthPairs`](New.Curve.md#newcurvedepthpairs), [`New.Curve.IntegralVacuum`](New.Curve.md#newcurveintegralvacuum), [`New.Curve.JetDivisibility`](New.Curve.md#newcurvejetdivisibility)

## New.Curve.DepthPairs

[Source](../../GRH/src/New/Curve/DepthPairs.lean) · 143 lines in the indexed edition

```text
Part of: Some jet is no more divisible than predicted (see New.Rows.GluedFormTheta).

This file: Choice of admissible pairs and numerical bound against the predicted valuation F(p).
Pairs construction: Frobenius couplings force a large coefficient on six copies.
```

**Imports**  [`New.Data.Weights`](New.Data.md#newdataweights), [`New.Curve.LiveSum`](New.Curve.md#newcurvelivesum)

**Used by**  [`New.Columns.ColumnDefs`](New.Columns.md#newcolumnscolumndefs)

## New.Curve.IntegralVacuum

[Source](../../GRH/src/New/Curve/IntegralVacuum.lean) · 93 lines in the indexed edition

```text
Part of: Tight frames and an integral standard theta function (see New.Curve.FrameSections).

Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Function mod m names an admissible sum of vacuum translates, with explicit denominator.
Integrally scaled vacuum and the module of standard data at p. Scaled vacuum has integral values
with bounded conjugates; some value is non-zero.
```

**Imports**  [`New.Curve.LiveSum`](New.Curve.md#newcurvelivesum), [`New.Seesaw.AdmissibleComb`](New.Seesaw.md#newseesawadmissiblecomb), [`New.Rows.StackedDeterminants`](New.Rows.md#newrowsstackeddeterminants)

**Used by**  [`New.Columns.ColumnDefs`](New.Columns.md#newcolumnscolumndefs), [`New.Curve.ConjugatesOfJets`](New.Curve.md#newcurveconjugatesofjets)

## New.Curve.ConjugatesOfJets

[Source](../../GRH/src/New/Curve/ConjugatesOfJets.lean) · 217 lines in the indexed edition

```text
Also holds known results stated on this proof's data: Galois action on CM theta functions and on
the finite Weil representation (known result; see Lib.CM.Reciprocity.SemilinearWeilLaw).

Part of: Tight frames and an integral standard theta function (see New.Curve.FrameSections).

This file: Standard data: stability, and p-adic bounds transfer from theta products to their jets.
Scaled jets of standard theta data are integral at every prime. One theta lift raises valuations by
the bound on jets of standard data. Galois conjugation of theta jets as semilinear map on Weil
space, with size bounds.
```

**Imports**  [`New.Curve.IntegralVacuum`](New.Curve.md#newcurveintegralvacuum), [`Lib.Cohomology.Etale.TestRings`](Lib.Cohomology.md#libcohomologyetaletestrings), [`Lib.CM.Reciprocity.SemilinearWeilLaw`](Lib.CM.md#libcmreciprocitysemilinearweillaw)

**Used by**  [`New.Exchange.CrudeModularData`](New.Exchange.md#newexchangecrudemodulardata)

## New.Curve.JetDivisibility

[Source](../../GRH/src/New/Curve/JetDivisibility.lean) · 107 lines in the indexed edition

```text
Divisibility of matrix jets at non-split primes. The jet of a series Θ along a polynomial Q is
(Q(∂)Θ)(0); the partners of a place σ are the −p^eσ. For p inert or ramified in K, jets of theta
products along products of minors have valuation bounded below, since each derivative gains and
couplings with partner places take back, leaving about (a/p − w)₊ at inert p for order a against
partner order w; this is the weight of the prime sum, and scaled jets are integral at every p. One-
and two-variable divisibility at inert p over an imaginary quadratic field is known. Related work:
Katz, Divisibilities, congruences, and Cartier duality, 1981; Chellali, Congruences entre nombres de
Bernoulli–Hurwitz dans le cas supersingulier, 1990; Fujiwara, Divisibilities of special values of
real analytic Eisenstein series, 1988; Bannai–Kobayashi–Yasuda, Radius of convergence of the p-adic
sigma function, 2017.

This file: Tilting matrices that kill Frobenius pairings at controlled determinant cost. Lower bound
for valuations of Schur jets when Frobenius couplings are silenced.
```

**Imports**  [`New.Core.ModuleIndex`](New.Core.md#newcoremoduleindex), [`New.Curve.LiveSum`](New.Curve.md#newcurvelivesum)

**Used by**  [`New.Seesaw.LiftCharacters`](New.Seesaw.md#newseesawliftcharacters)

## New.Curve.KatzDivisibility

[Source](../../GRH/src/New/Curve/KatzDivisibility.lean) · 39 lines in the indexed edition

```text
Known results stated on this proof's data: Sharpness of Katz's divisibility for invariant
derivatives on a CM formal group (known result; see Lib.General.Algebra.DepthBounds).

This file: Sharpness of Katz's divisibility, by a multiplicative inequality between jets.
```

**Imports**  [`Lib.CM.LocalHeight.EulerAdditionFormula`](Lib.CM.md#libcmlocalheighteuleradditionformula), [`New.Curve.FormalParameter`](New.Curve.md#newcurveformalparameter)

**Used by**  [`New.Rows.GluedFormTheta`](New.Rows.md#newrowsgluedformtheta)
