# New.Exchange

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## New.Exchange.GridParameters

[Source](../../GRH/src/New/Exchange/GridParameters.lean) · 173 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: Index sets, signs, parameters of grids and triangles; gaps, interlacing and
matching.
```

**Imports**  [`New.Seesaw.IndexTypes`](New.Seesaw.md#newseesawindextypes), [`Lib.Weil.Lift.Edge`](Lib.Weil.md#libweilliftedge)

**Used by**  [`New.Trace.GoodIdempotent`](New.Trace.md#newtracegoodidempotent)

## New.Exchange.LValueRatio

[Source](../../GRH/src/New/Exchange/LValueRatio.lean) · 42 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Set-up for this proof: general results applied to the objects of this proof.

This file: Finitely many pairs (character, integer), from finiteness of tame Hecke characters.
Powers of tame characters, m-fold twists, characters of the chain. Ratio of twisted to untwisted
Hecke L-value; the trivial twist.
```

**Imports**  [`New.Seesaw.IndexTypes`](New.Seesaw.md#newseesawindextypes)

**Used by**  [`New.Columns.ColumnDefs`](New.Columns.md#newcolumnscolumndefs)

## New.Exchange.SteepParameters

[Source](../../GRH/src/New/Exchange/SteepParameters.lean) · 27 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: The chosen parameters satisfy the steepness hypothesis of the Laplace-method lemma.
```

**Imports**  [`New.DiscreteSeries.RestrictionLemma`](New.DiscreteSeries.md#newdiscreteseriesrestrictionlemma), [`New.Trace.GoodIdempotent`](New.Trace.md#newtracegoodidempotent)

**Used by**  [`New.Exchange.RowsReached`](New.Exchange.md#newexchangerowsreached), [`New.Filling.FillingData`](New.Filling.md#newfillingfillingdata)

## New.Exchange.BlockPartners

[Source](../../GRH/src/New/Exchange/BlockPartners.lean) · 102 lines in the indexed edition

```text
Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

Part of: Exchange of theta kernels with explicit determinant polynomials (see New.Rows.Carrier).

This file: Sections over cosets; matched pairs are GL-stable and determined by one side. Block
determinant functions on the open cell are partners, by Jacobi's complementary minors.
```

**Imports**  [`Lib.Weil.GaussSum.ShearInvariance`](Lib.Weil.md#libweilgausssumshearinvariance)

**Used by**  [`New.Exchange.SquareLawFourier`](New.Exchange.md#newexchangesquarelawfourier), [`New.Exchange.PartnersMatch`](New.Exchange.md#newexchangepartnersmatch)

## New.Exchange.DeterminantVectors

[Source](../../GRH/src/New/Exchange/DeterminantVectors.lean) · 137 lines in the indexed edition

```text
Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: Determinant vectors in Fock space are cone integrals of determinant vectors one floor
up.
```

**Imports**  [`Lib.Weil.MixedModel.EquivariantCoefficients`](Lib.Weil.md#libweilmixedmodelequivariantcoefficients)

**Used by**  [`New.Exchange.SquareLawFourier`](New.Exchange.md#newexchangesquarelawfourier)

## New.Exchange.SquareLawFourier

[Source](../../GRH/src/New/Exchange/SquareLawFourier.lean) · 214 lines in the indexed edition

```text
Part of: Lift then descent is proportional to descent then lift (see New.Exchange.OneSquare).

Part of: Injectivity and norm of a chain of theta lifts (see New.Exchange.TriangleArrows).

This file: Theta integrals under change to an isometric or opposite hermitian space. Finite-ring
algebra of partner functions: shear identity and kernel with root-of-unity coefficients. Square
identity for Fourier-transformed data over a finite ring, via matrix Gauss sums.
```

**Imports**  [`New.Exchange.BlockPartners`](New.Exchange.md#newexchangeblockpartners), [`New.Exchange.DeterminantVectors`](New.Exchange.md#newexchangedeterminantvectors)

**Used by**  [`New.Exchange.EqualRankValue`](New.Exchange.md#newexchangeequalrankvalue), [`New.Seesaw.PairTensorData`](New.Seesaw.md#newseesawpairtensordata)

## New.Exchange.PartnersMatch

[Source](../../GRH/src/New/Exchange/PartnersMatch.lean) · 23 lines in the indexed edition

```text
Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

This file: Locally constant partner data are matched pairs.
```

**Imports**  [`New.Exchange.BlockPartners`](New.Exchange.md#newexchangeblockpartners)

**Used by**  [`New.Exchange.StableSpaces`](New.Exchange.md#newexchangestablespaces)

## New.Exchange.StableSpaces

[Source](../../GRH/src/New/Exchange/StableSpaces.lean) · 85 lines in the indexed edition

```text
Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

This file: A stable space containing a standard datum contains all partner data.
```

**Imports**  [`New.Exchange.PartnersMatch`](New.Exchange.md#newexchangepartnersmatch)

**Used by**  [`New.Exchange.ExchangeDifference`](New.Exchange.md#newexchangeexchangedifference)

## New.Exchange.ExchangeDifference

[Source](../../GRH/src/New/Exchange/ExchangeDifference.lean) · 57 lines in the indexed edition

```text
Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

This file: Difference of both theta integrals is an equivariant functional of one partner datum.
```

**Imports**  [`New.Exchange.StableSpaces`](New.Exchange.md#newexchangestablespaces), [`Lib.Weil.DualPair.ThetaIntegralLaws`](Lib.Weil.md#libweildualpairthetaintegrallaws)

**Used by**  [`New.Exchange.StandardCoefficients`](New.Exchange.md#newexchangestandardcoefficients)

## New.Exchange.StandardCoefficients

[Source](../../GRH/src/New/Exchange/StandardCoefficients.lean) · 75 lines in the indexed edition

```text
Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

This file: If coefficients at unimodular indices vanish, all standard ramified data are killed.
```

**Imports**  [`New.Exchange.ExchangeDifference`](New.Exchange.md#newexchangeexchangedifference), [`Lib.Weil.MixedModel.EquivariantCoefficients`](Lib.Weil.md#libweilmixedmodelequivariantcoefficients)

**Used by**  [`New.Exchange.LowRankIdentity`](New.Exchange.md#newexchangelowrankidentity)

## New.Exchange.NonnegativeVanishing

[Source](../../GRH/src/New/Exchange/NonnegativeVanishing.lean) · 100 lines in the indexed edition

```text
Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

This file: Theta integral coefficient vanishes at forms not negative definite, by circle weights.
```

**Imports**  [`Lib.Weil.MixedModel.EquivariantCoefficients`](Lib.Weil.md#libweilmixedmodelequivariantcoefficients)

**Used by**  [`New.Exchange.LowRankIdentity`](New.Exchange.md#newexchangelowrankidentity)

## New.Exchange.LowRankIdentity

[Source](../../GRH/src/New/Exchange/LowRankIdentity.lean) · 201 lines in the indexed edition

```text
Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

This file: Orbit terms of theta kernel with standard ramified datum at parabolic points. Slice of
the standard datum factors over the two summands. Equal-rank theta integral is constant; exchange
identity at top of the tower.
```

**Imports**  [`Lib.SiegelWeil.Tower.LargeSideConstantTerm`](Lib.SiegelWeil.md#libsiegelweiltowerlargesideconstantterm), [`New.Exchange.StandardCoefficients`](New.Exchange.md#newexchangestandardcoefficients), [`New.Exchange.NonnegativeVanishing`](New.Exchange.md#newexchangenonnegativevanishing)

**Used by**  [`New.Exchange.RealPair`](New.Exchange.md#newexchangerealpair)

## New.Exchange.RealPair

[Source](../../GRH/src/New/Exchange/RealPair.lean) · 129 lines in the indexed edition

```text
Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

This file: Matched real data giving the exchange identity at the top of the tower.
```

**Imports**  [`Lib.Weil.MixedModel.RapidSections`](Lib.Weil.md#libweilmixedmodelrapidsections), [`New.Exchange.LowRankIdentity`](New.Exchange.md#newexchangelowrankidentity)

**Used by**  [`New.Exchange.EqualRankValue`](New.Exchange.md#newexchangeequalrankvalue)

## New.Exchange.EqualRankValue

[Source](../../GRH/src/New/Exchange/EqualRankValue.lean) · 204 lines in the indexed edition

```text
Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

This file: Removing hyperbolic planes from both sides preserves the exchange identity. Exchange
identity for all partners, constant known up to the equal-rank constant lambda. Modulus of the
equal-rank theta constant is a nonzero multiple of Hecke L-values.
```

**Imports**  [`Lib.Weil.DualPair.Flip`](Lib.Weil.md#libweildualpairflip), [`New.Exchange.SquareLawFourier`](New.Exchange.md#newexchangesquarelawfourier), [`New.Exchange.RealPair`](New.Exchange.md#newexchangerealpair)

**Used by**  [`New.Exchange.ExchangeTheorem`](New.Exchange.md#newexchangeexchangetheorem)

## New.Exchange.ExchangeTheorem

[Source](../../GRH/src/New/Exchange/ExchangeTheorem.lean) · 46 lines in the indexed edition

```text
Exchange theorem for theta integrals of complementary rank. If the ranks and negative signs of hermitian spaces V, V' over a CM field add up to those of W (few negative), with rk V − rk V' = 2e ≥ 0, then theta integrals over U(V) and U(V') agree on matched ramified data up to a nonzero constant sized by the conductor and Hecke L-values at 1,…,e, so theta lifts can be exchanged. Equal theta lifts of characters of complementary groups are known for trivial characters (Siegel–Weil) and for O(3), O(1) to Mp(2). Related work: Snitz, Theta correspondence of automorphic characters (thesis), 2003; Erez, Matchings of theta lifts of automorphic characters, arXiv 2401.13469, 2024; Gan–Qiu–Takeda, The regularized Siegel–Weil formula (second term identity), 2014.
```

**Imports**  [`Lib.ClassField.HeckeCharacter.LevelModulus`](Lib.ClassField.md#libclassfieldheckecharacterlevelmodulus), [`New.Exchange.EqualRankValue`](New.Exchange.md#newexchangeequalrankvalue)

**Used by**  [`New.Exchange.OneSquare`](New.Exchange.md#newexchangeonesquare), [`New.Exchange.TriangleLevelExponent`](New.Exchange.md#newexchangetrianglelevelexponent), [`New.Rows.Carrier`](New.Rows.md#newrowscarrier)

## New.Exchange.OneSquare

[Source](../../GRH/src/New/Exchange/OneSquare.lean) · 126 lines in the indexed edition

```text
Lift then descent is proportional to descent then lift. Between forms on two unitary groups,
passing up through a larger group or down through a smaller one by theta lifts agrees on matched
ramified data, up to the L-value constant of the exchange theorem and a possibly zero factor free of
the twist, and this moves lifts past each other in chains. The seesaw principle and a rank-one
exchange of periods are known. Related work: Kudla, Seesaw dual reductive pairs, 1984; Chan, Period
identities of CM forms on quaternion algebras, 2020; He, Compositions of theta correspondences,
2005.

This file: Up-then-down and down-then-up theta lifts agree on partner data up to L-values.
```

**Imports**  [`Lib.SiegelWeil.RallisInner.SharpData`](Lib.SiegelWeil.md#libsiegelweilrallisinnersharpdata), [`New.Exchange.ExchangeTheorem`](New.Exchange.md#newexchangeexchangetheorem)

**Used by**  [`New.Exchange.TriangleArrows`](New.Exchange.md#newexchangetrianglearrows), [`New.Exchange.RowLadder`](New.Exchange.md#newexchangerowladder)

## New.Exchange.TriangleNorms

[Source](../../GRH/src/New/Exchange/TriangleNorms.lean) · 63 lines in the indexed edition

```text
Part of: Injectivity and norm of a chain of theta lifts (see New.Exchange.TriangleArrows).

This file: Abstract triangle of maps: chains are injective, Gram determinant factors over first
arrows.
```

**Imports**  [`Lib.Weil.GaussSum.LocalHomUnit`](Lib.Weil.md#libweilgausssumlocalhomunit)

**Used by**  [`New.Exchange.CostOfSquares`](New.Exchange.md#newexchangecostofsquares)

## New.Exchange.AlgebraicPartDefs

[Source](../../GRH/src/New/Exchange/AlgebraicPartDefs.lean) · 251 lines in the indexed edition

```text
Set-up for this proof: general results applied to the objects of this proof.

This file: Weights, Harish-Chandra parameters and ranks of the spaces fit the lift hypotheses. Theta
lift of the trivial character of U(1); the splitting carries the Hecke character. Names for the lift
of a pair's character, its denominator and normalised norm.
```

**Imports**  [`New.Forms.AuxiliaryPair`](New.Forms.md#newformsauxiliarypair), [`New.Trace.GoodIdempotent`](New.Trace.md#newtracegoodidempotent)

**Used by**  [`New.SiegelWeil.AuxPairVanishing`](New.SiegelWeil.md#newsiegelweilauxpairvanishing), [`New.Seesaw.GradingsOfY`](New.Seesaw.md#newseesawgradingsofy), [`New.Selmer.FitTwists`](New.Selmer.md#newselmerfittwists)

## New.Exchange.CharacterLiftNorm

[Source](../../GRH/src/New/Exchange/CharacterLiftNorm.lean) · 236 lines in the indexed edition

```text
Set-up for this proof: general results applied to the objects of this proof.

How the norm of a theta lift depends on twists. For every tame twist, the theta lift from U(W_j) to
a definite unitary group of much larger rank is injective, and its Gram form is a non-zero
twist-free constant times an explicit count at the level and the twist's conductor times a sum of
Hecke operators, which also enters the chain's norm and so cancels. The Rallis inner product in the
convergent range, with small-support data giving injectivity at a level, is known. Related work:
J.-S. Li, Non-vanishing theorems for the cohomology of certain arithmetic quotients, 1992;
Cossutta–Marshall, Theta lifting and cohomology growth in p-adic towers, arXiv 1106.2765, 2011;
Rallis, Injectivity properties of liftings associated to Weil representations, 1984; Rallis,
L-functions and the oscillator representation, 1987.

Also holds known results stated on this proof's data: Critical Hecke L-values of CM fields as
squared norms of theta lifts from U(1) (known result; see Lib.SiegelWeil.RallisInner.SharpData).

This file: Norm of the adjoint lift from W_j: twist-free constant, explicit count, Hecke sum.
Squared norm of the theta lift from U(1) is a Hecke L-value.
```

**Imports**  [`Lib.Weil.CompactLift.RallisFormula`](Lib.Weil.md#libweilcompactliftrallisformula), [`New.Seesaw.GradingsOfY`](New.Seesaw.md#newseesawgradingsofy), [`New.Selmer.FitTwists`](New.Selmer.md#newselmerfittwists)

**Used by**  [`New.Exchange.TriangleLevelExponent`](New.Exchange.md#newexchangetrianglelevelexponent)

## New.Exchange.CrudeModularData

[Source](../../GRH/src/New/Exchange/CrudeModularData.lean) · 129 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Part of: Crude denominators and conjugate bounds for theta jets (see New.Rows.MemberKernels).

Part of: Scaled Hecke operators repair divisibility at inert primes pairing tops (see
New.Columns.LocalStatement).

This file: Kernels, data and the definite chain B of the proof, named. The level generator's ideal
is the product of the chosen primes. Marked primes above a served prime, integral forms, even
places, counts of low columns. Functions modulo a modulus give crude data, by finite Fourier
expansion.
```

**Imports**  [`New.Curve.ConjugatesOfJets`](New.Curve.md#newcurveconjugatesofjets), [`New.Columns.ColumnDefs`](New.Columns.md#newcolumnscolumndefs)

**Used by**  [`New.Rows.MemberKernels`](New.Rows.md#newrowsmemberkernels), [`New.Columns.JetExponentBound`](New.Columns.md#newcolumnsjetexponentbound)

## New.Exchange.GridModuli

[Source](../../GRH/src/New/Exchange/GridModuli.lean) · 138 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: Lifts are killed by the Hecke polynomial at smallest root; real data exist. Orders,
weights, gaps and numerical bounds for the proof's spaces. Support of the proof's moduli and
tameness of its characters.
```

**Imports**  [`New.Selmer.FitTwists`](New.Selmer.md#newselmerfittwists), [`New.Rows.LineCoordinates`](New.Rows.md#newrowslinecoordinates)

**Used by**  [`New.Seesaw.PairTensorData`](New.Seesaw.md#newseesawpairtensordata), [`New.Rows.NaturalFormNear`](New.Rows.md#newrowsnaturalformnear)

## New.Exchange.TriangleLevelExponent

[Source](../../GRH/src/New/Exchange/TriangleLevelExponent.lean) · 164 lines in the indexed edition

```text
Set-up for this proof: size bookkeeping for the data of this proof.

Also holds known results stated on this proof's data: Critical Hecke L-values of CM fields as
squared norms of theta lifts from U(1) (known result; see Lib.SiegelWeil.RallisInner.SharpData).

Also holds known results stated on this proof's data: Integral group-ring elements interpolating
twisted Hecke L-values, with norm relations (known result; see New.Selmer.ValueFamilies).

This file: Integrality of the lift; integral group-ring element interpolating tame twists of
L-values. Normalised squared norm of a character's theta lift is constant times Hecke L-value.
Exchange constant for a twist rewritten through L-value ratios and conductor norms. Spaces and
characters of the triangle of lifts.
```

**Imports**  [`New.Exchange.ExchangeTheorem`](New.Exchange.md#newexchangeexchangetheorem), [`New.Exchange.CharacterLiftNorm`](New.Exchange.md#newexchangecharacterliftnorm), [`New.Rows.LineArithmetic`](New.Rows.md#newrowslinearithmetic), [`New.Seesaw.PairTensorData`](New.Seesaw.md#newseesawpairtensordata)

**Used by**  [`New.Exchange.CostOfSquares`](New.Exchange.md#newexchangecostofsquares), [`New.Selmer.LevelPlacesChosen`](New.Selmer.md#newselmerlevelplaceschosen), [`New.Exchange.AlgebraicPartConjugates`](New.Exchange.md#newexchangealgebraicpartconjugates)

## New.Exchange.CostOfSquares

[Source](../../GRH/src/New/Exchange/CostOfSquares.lean) · 61 lines in the indexed edition

```text
Set-up for this proof: general results applied to the objects of this proof.

This file: Cost in squares bookkeeping; exchange constants on the data cost one square.
```

**Imports**  [`New.Exchange.TriangleNorms`](New.Exchange.md#newexchangetrianglenorms), [`New.SiegelWeil.DescentsVanishPlanes`](New.SiegelWeil.md#newsiegelweildescentsvanishplanes), [`New.Exchange.TriangleLevelExponent`](New.Exchange.md#newexchangetrianglelevelexponent)

**Used by**  [`New.Exchange.TriangleArrows`](New.Exchange.md#newexchangetrianglearrows), [`New.Exchange.RowLadder`](New.Exchange.md#newexchangerowladder)

## New.Exchange.TriangleArrows

[Source](../../GRH/src/New/Exchange/TriangleArrows.lean) · 178 lines in the indexed edition

```text
Injectivity and norm of a chain of theta lifts. The chain of m theta lifts from U(Y_0) to the
definite U(Y_m), mostly outside the range of Rallis's formula, is injective at level g, and on rows
its Gram determinant is the product of the determinants of m Hecke-type operators times a power of
one scalar that costs little height at the chosen twists. Norm and injectivity of one cuspidal theta
lift, also below Weil's range, are known. Related work: Gan–Qiu–Takeda, Regularized Siegel–Weil
formula and Rallis inner product formula (Thm 1.3), 2014; Bruinier–Funke, Injectivity of the
Kudla–Millson lift, 2010; He, Compositions of theta correspondences, 2005.

Set-up for this proof: general results applied to the objects of this proof.

This file: The lifts and descents of the data form a triangle with two laws.
```

**Imports**  [`New.Exchange.OneSquare`](New.Exchange.md#newexchangeonesquare), [`New.Exchange.CostOfSquares`](New.Exchange.md#newexchangecostofsquares)

**Used by**  [`New.Exchange.RowsReached`](New.Exchange.md#newexchangerowsreached), [`New.Exchange.ChainNorms`](New.Exchange.md#newexchangechainnorms)

## New.Exchange.RowsReached

[Source](../../GRH/src/New/Exchange/RowsReached.lean) · 153 lines in the indexed edition

```text
Every row pairs with a restriction of explicit level. Every nonzero form of level g on the
indefinite U(Y_0) pairs nontrivially with the restriction of a real translate of a form on a unitary
group of rank one more, descended from a definite group at a principal level of explicit depth, so
the construction of crude rows reaches all rows. Nonvanishing periods via Poincaré series of deep
level and restriction results of Burger–Sarnak type are known. Related work: Prasad–Schulze-Pillot,
Generalised form of a conjecture of Jacquet, 2008; Harris, Testing rationality of coherent
cohomology of Shimura varieties, 2014; Muić, Fourier coefficients of automorphic forms and
integrable discrete series, 2015.

This file: Descent chain is the transpose of the lift chain, hence onto. Form orthogonal to
restrictions of explicit deep level from rank one more vanishes.
```

**Imports**  [`New.Exchange.SteepParameters`](New.Exchange.md#newexchangesteepparameters), [`New.Exchange.TriangleArrows`](New.Exchange.md#newexchangetrianglearrows)

**Used by**  [`New.Exchange.CrudeRows`](New.Exchange.md#newexchangecruderows)

## New.Exchange.GridMove

[Source](../../GRH/src/New/Exchange/GridMove.lean) · 289 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Part of: Crude rows: integral twisted lifts and bounded conjugates (see New.Exchange.CrudeRows).

This file: Tuples of matrices, tidy data on paths, and the periods of the staircase. Weights,
levels, kernels and final period along the definite edges of the grids.
```

**Imports**  [`New.Seesaw.PairTensorData`](New.Seesaw.md#newseesawpairtensordata)

**Used by**  [`New.Exchange.RowLadder`](New.Exchange.md#newexchangerowladder)

## New.Exchange.RowLadder

[Source](../../GRH/src/New/Exchange/RowLadder.lean) · 58 lines in the indexed edition

```text
Set-up for this proof: general results applied to the objects of this proof.

Part of: Crude rows: integral twisted lifts and bounded conjugates (see New.Exchange.CrudeRows).

This file: The one-square lemma applied to a grid square, constant costing one square.
```

**Imports**  [`New.Exchange.OneSquare`](New.Exchange.md#newexchangeonesquare), [`New.Exchange.CostOfSquares`](New.Exchange.md#newexchangecostofsquares), [`New.Exchange.GridMove`](New.Exchange.md#newexchangegridmove)

**Used by**  [`New.Exchange.GridFirstColumns`](New.Exchange.md#newexchangegridfirstcolumns), [`New.Rows.MonomialCoefficientVector`](New.Rows.md#newrowsmonomialcoefficientvector)

## New.Exchange.GridFirstColumns

[Source](../../GRH/src/New/Exchange/GridFirstColumns.lean) · 271 lines in the indexed edition

```text
Part of: Crude rows: integral twisted lifts and bounded conjugates (see New.Exchange.CrudeRows).

This file: Twist-free restriction projected to level g; periods under translation; index ratios.
```

**Imports**  [`New.Exchange.RowLadder`](New.Exchange.md#newexchangerowladder)

**Used by**  [`New.Exchange.CrudeRows`](New.Exchange.md#newexchangecruderows)

## New.Exchange.CrudeRows

[Source](../../GRH/src/New/Exchange/CrudeRows.lean) · 238 lines in the indexed edition

```text
Crude rows, with integral twisted lifts and bounded conjugates. Forms of level g on the
indefinite U(Y_0) are spanned by forms whose untwisted chain of
lifts has all conjugates explicitly bounded, and whose twisted chains are integral at primes prime
to the conductor after one scalar per twist that costs little height at the chosen twists.
Rationality or integrality of theta lifts via seesaw identities and periods along U(n+1)⊃U(n) is
known. Related work: Harris, Cohomological automorphic forms on unitary groups I, 1999; Prasanna,
Integrality of a ratio of Petersson norms, 2006; Grobner–Harris–Lin, Factorization of periods, 2025.

This file: The main result `Data.crude_rows`. Pairings of twisted chains of all rows are multiples
of the end period.
```

**Imports**  [`New.Exchange.RowsReached`](New.Exchange.md#newexchangerowsreached), [`New.Exchange.GridFirstColumns`](New.Exchange.md#newexchangegridfirstcolumns)

**Used by**  [`New.Endgame.LongForms`](New.Endgame.md#newendgamelongforms)

## New.Exchange.ChainNorms

[Source](../../GRH/src/New/Exchange/ChainNorms.lean) · 53 lines in the indexed edition

```text
Part of: Injectivity and norm of a chain of theta lifts (see New.Exchange.TriangleArrows).

This file: Chain of theta lifts is injective; its inner product and level index count.
```

**Imports**  [`New.Exchange.TriangleArrows`](New.Exchange.md#newexchangetrianglearrows)

**Used by**  [`New.Trace.LabelRigidity`](New.Trace.md#newtracelabelrigidity)

## New.Exchange.AlgebraicPartConjugates

[Source](../../GRH/src/New/Exchange/AlgebraicPartConjugates.lean) · 80 lines in the indexed edition

```text
This file: Galois conjugate of the lift is the lift for the conjugate Hecke character. Galois
conjugates of the lift's squared norm: factorials over periods, error bounded below.
```

**Imports**  [`New.Exchange.TriangleLevelExponent`](New.Exchange.md#newexchangetrianglelevelexponent)

**Used by**  [`New.Rows.Separation`](New.Rows.md#newrowsseparation)
