# New.Seesaw

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## New.Seesaw.IndexTypes

[Source](../../GRH/src/New/Seesaw/IndexTypes.lean) · 310 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: Different generator and root discriminant lie between x^10 and x^12. Chosen places above
g, tame characters there, base characters and pairs for the data. Row parameter, level prime N and
its size, tame twists, characters of the lifts. Index types, signs, parameters, level group and good
idempotent for the proof's spaces.
```

**Imports**  [`New.Trace.BadShare`](New.Trace.md#newtracebadshare), [`New.Data.Weights`](New.Data.md#newdataweights)

**Used by**  [`New.Data.DataExist`](New.Data.md#newdatadataexist), [`New.Seesaw.FramesForY`](New.Seesaw.md#newseesawframesfory), [`New.Exchange.GridParameters`](New.Exchange.md#newexchangegridparameters), [`New.Exchange.LValueRatio`](New.Exchange.md#newexchangelvalueratio), [`New.Data.ChosenPlaceLevels`](New.Data.md#newdatachosenplacelevels)

## New.Seesaw.LatticeAndTorsionDefs

[Source](../../GRH/src/New/Seesaw/LatticeAndTorsionDefs.lean) · 54 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Lattice basis `gradedLatticeBasis`, admissible combinations of translates with controlled
denominators and size.
```

**Imports**  [`Lib.CM.Sigma.PadicSeriesDefs`](Lib.CM.md#libcmsigmapadicseriesdefs), [`Lib.Weil.Periods.DegreeAndUnipotent`](Lib.Weil.md#libweilperiodsdegreeandunipotent)

**Used by**  [`New.Seesaw.FramesForY`](New.Seesaw.md#newseesawframesfory), [`New.Seesaw.IntegralAway`](New.Seesaw.md#newseesawintegralaway), [`New.Seesaw.EqualLinesOrbit`](New.Seesaw.md#newseesawequallinesorbit)

## New.Seesaw.FramesForY

[Source](../../GRH/src/New/Seesaw/FramesForY.lean) · 34 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: Glued lattice is unimodular and real frames exist for the spaces Y_j.
```

**Imports**  [`New.Seesaw.LatticeAndTorsionDefs`](New.Seesaw.md#newseesawlatticeandtorsiondefs), [`New.Seesaw.IndexTypes`](New.Seesaw.md#newseesawindextypes)

**Used by**  [`New.Trace.GoodIdempotent`](New.Trace.md#newtracegoodidempotent)

## New.Seesaw.NamesAtSplitLevel

[Source](../../GRH/src/New/Seesaw/NamesAtSplitLevel.lean) · 515 lines in the indexed edition

```text
Set-up for this proof: dictionaries between two encodings of the same objects.

Part of: Trading denominators at the level prime for a column operator (see
New.Columns.TwistedHeckeType).

This file: Abstract lift laws mod N; Gauss-sum Hecke operator slides through a chain of lifts.
Jointly invariant chain of lifts is a plain sum over tuples of classes. Translates with denominator
N on a pair rewritten as named data modulo N.
```

**Imports**  [`Lib.Weil.Lift.Staircase`](Lib.Weil.md#libweilliftstaircase)

**Used by**  [`New.Columns.ColumnDefs`](New.Columns.md#newcolumnscolumndefs), [`New.Seesaw.AdmissibleEvaluation`](New.Seesaw.md#newseesawadmissibleevaluation)

## New.Seesaw.IntegralAway

[Source](../../GRH/src/New/Seesaw/IntegralAway.lean) · 27 lines in the indexed edition

```text
Set-up for this proof: size bookkeeping for the data of this proof.

Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM field
(known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

Part of: Congruence subgroups and level structures of adelic groups (known result; see
Lib.Adelic.Unitary.CongruenceLevel).

This file: Integrality away from q of quotients; at elements integral above l, the Weil factor and
characters of the determinant are l-adic units.
```

**Imports**  [`New.Seesaw.LatticeAndTorsionDefs`](New.Seesaw.md#newseesawlatticeandtorsiondefs), [`Lib.Adelic.CuspForms.ClassReps`](Lib.Adelic.md#libadeliccuspformsclassreps), [`Lib.ClassField.HeckeCharacter.SplittingCharOnU1`](Lib.ClassField.md#libclassfieldheckecharactersplittingcharonu1), [`Lib.Weil.DualPair.PairSplitting`](Lib.Weil.md#libweildualpairpairsplitting)

**Used by**  [`New.Seesaw.AdmissibleComb`](New.Seesaw.md#newseesawadmissiblecomb)

## New.Seesaw.AdmissibleComb

[Source](../../GRH/src/New/Seesaw/AdmissibleComb.lean) · 81 lines in the indexed edition

```text
Set-up for this proof: size bookkeeping for the data of this proof.

This file: Calculus of finite combinations tracking support, denominator and size of conjugates.
```

**Imports**  [`New.Seesaw.IntegralAway`](New.Seesaw.md#newseesawintegralaway)

**Used by**  [`New.Curve.IntegralVacuum`](New.Curve.md#newcurveintegralvacuum), [`New.Seesaw.MovedVacuumComb`](New.Seesaw.md#newseesawmovedvacuumcomb)

## New.Seesaw.EdgePair

[Source](../../GRH/src/New/Seesaw/EdgePair.lean) · 254 lines in the indexed edition

```text
Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Finite part of the zero term; its frequency lies in the dual period lattice. Two lifts as
one arrow: weight-zero splitting, finite evaluation map and its equivariance.
```

**Imports**  [`Lib.Weil.DualPair.TwoEdgesOnePair`](Lib.Weil.md#libweildualpairtwoedgesonepair)

**Used by**  [`New.Seesaw.DoubleLiftValue`](New.Seesaw.md#newseesawdoubleliftvalue), [`New.Seesaw.AdmissibleEvaluation`](New.Seesaw.md#newseesawadmissibleevaluation), [`New.Seesaw.LinesStep`](New.Seesaw.md#newseesawlinesstep)

## New.Seesaw.IntegralAsCosetSum

[Source](../../GRH/src/New/Seesaw/IntegralAsCosetSum.lean) · 103 lines in the indexed edition

```text
Part of: Unfolded periods as finite sums with controlled denominators (see
New.Seesaw.SeesawTheorem).

This file: Finite coset cut with multiplicities dividing powers of q; period as weighted finite
sum.
```

**Imports**  [`Lib.Weil.Periods.UnfoldingStep`](Lib.Weil.md#libweilperiodsunfoldingstep)

**Used by**  [`New.Seesaw.DoubleLiftValue`](New.Seesaw.md#newseesawdoubleliftvalue)

## New.Seesaw.DoubleLiftValue

[Source](../../GRH/src/New/Seesaw/DoubleLiftValue.lean) · 113 lines in the indexed edition

```text
Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

Part of: Theta lift for a definite unitary pair as a class sum on algebraic modular forms (known
result; see Lib.Weil.CompactLift.RallisFormula).

This file: Two unfolding steps equal a double theta lift of the evaluated datum.
```

**Imports**  [`New.Seesaw.EdgePair`](New.Seesaw.md#newseesawedgepair), [`New.Seesaw.IntegralAsCosetSum`](New.Seesaw.md#newseesawintegralascosetsum)

**Used by**  [`New.Seesaw.GradingsOfY`](New.Seesaw.md#newseesawgradingsofy)

## New.Seesaw.GradingsOfY

[Source](../../GRH/src/New/Seesaw/GradingsOfY.lean) · 216 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Set-up for this proof: general results applied to the objects of this proof.

This file: Levels, finite data, Weil actions and tame characters of the row lifts. Defines the
indefinite chain of theta lifts, its levels, character and equivariance law. Gradings of the spaces
Y_k and evaluated finite data for each pair.
```

**Imports**  [`New.Seesaw.DoubleLiftValue`](New.Seesaw.md#newseesawdoubleliftvalue), [`Lib.SiegelWeil.RallisInner.SharpData`](Lib.SiegelWeil.md#libsiegelweilrallisinnersharpdata), [`New.Exchange.AlgebraicPartDefs`](New.Exchange.md#newexchangealgebraicpartdefs)

**Used by**  [`New.Exchange.CharacterLiftNorm`](New.Exchange.md#newexchangecharacterliftnorm), [`New.Seesaw.PairTensorData`](New.Seesaw.md#newseesawpairtensordata), [`New.Filling.PoincareSeries`](New.Filling.md#newfillingpoincareseries)

## New.Seesaw.MovedVacuumComb

[Source](../../GRH/src/New/Seesaw/MovedVacuumComb.lean) · 20 lines in the indexed edition

```text
Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: A moved translate of the vacuum is an admissible average of vacuum translates.
```

**Imports**  [`New.Seesaw.AdmissibleComb`](New.Seesaw.md#newseesawadmissiblecomb)

**Used by**  [`New.Rows.MemberKernels`](New.Rows.md#newrowsmemberkernels), [`New.Seesaw.AdmissibleEvaluation`](New.Seesaw.md#newseesawadmissibleevaluation)

## New.Seesaw.PairTensorData

[Source](../../GRH/src/New/Seesaw/PairTensorData.lean) · 214 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: Integral branching pairing for interlacing weights; definite periods as class sums, norm
bound. Names for spaces, characters, levels, lifts and descents on the two grids.
```

**Imports**  [`New.Exchange.SquareLawFourier`](New.Exchange.md#newexchangesquarelawfourier), [`Lib.GLn.Dual.DualWeights`](Lib.GLn.md#libglndualdualweights), [`New.Seesaw.GradingsOfY`](New.Seesaw.md#newseesawgradingsofy), [`New.Columns.ChainValuation`](New.Columns.md#newcolumnschainvaluation), [`New.Exchange.GridModuli`](New.Exchange.md#newexchangegridmoduli)

**Used by**  [`New.Exchange.TriangleLevelExponent`](New.Exchange.md#newexchangetrianglelevelexponent), [`New.Exchange.GridMove`](New.Exchange.md#newexchangegridmove), [`New.Seesaw.GoodDatumExists`](New.Seesaw.md#newseesawgooddatumexists)

## New.Seesaw.LiftCharacters

[Source](../../GRH/src/New/Seesaw/LiftCharacters.lean) · 218 lines in the indexed edition

```text
Set-up for this proof: dictionaries between two encodings of the same objects.

Part of: Trading denominators at the level prime for a column operator (see
New.Columns.TwistedHeckeType).

This file: Column level at N read as conjugated mirabolic group; restriction keeps valuation, size.
Index bound at N for preimage of the lattice under the Gauss-sum operator power. Splitting
characters of the chain: unramified above the level prime, double splitting.
```

**Imports**  [`New.Curve.JetDivisibility`](New.Curve.md#newcurvejetdivisibility), [`New.Columns.ChainValuation`](New.Columns.md#newcolumnschainvaluation)

**Used by**  [`New.Columns.TwistedHeckeType`](New.Columns.md#newcolumnstwistedhecketype)

## New.Seesaw.EqualLinesOrbit

[Source](../../GRH/src/New/Seesaw/EqualLinesOrbit.lean) · 100 lines in the indexed edition

```text
Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

Part of: Unfolded periods as finite sums with controlled denominators (see
New.Seesaw.SeesawTheorem).

This file: Lattice bases adapted to the flag, their diagonal lines, nearness and glue conditions.
Lattices with equal adapted lines lie in one double coset, by integral Witt.
```

**Imports**  [`New.Seesaw.LatticeAndTorsionDefs`](New.Seesaw.md#newseesawlatticeandtorsiondefs), [`Lib.Weil.Periods.DegreeOfT`](Lib.Weil.md#libweilperiodsdegreeoft)

**Used by**  [`New.Seesaw.StandardLatticeLevel`](New.Seesaw.md#newseesawstandardlatticelevel), [`New.Seesaw.LinesStep`](New.Seesaw.md#newseesawlinesstep)

## New.Seesaw.StandardLatticeLevel

[Source](../../GRH/src/New/Seesaw/StandardLatticeLevel.lean) · 30 lines in the indexed edition

```text
Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Under `Grading.SpansLattice`, the inclusion U(X) → U(V) maps a congruence
subgroup mod π into `Kf`; base case of the support bound.
```

**Imports**  [`New.Seesaw.EqualLinesOrbit`](New.Seesaw.md#newseesawequallinesorbit), [`New.Filling.LatticeChart`](New.Filling.md#newfillinglatticechart)

**Used by**  [`New.Seesaw.UnfoldingStages`](New.Seesaw.md#newseesawunfoldingstages)

## New.Seesaw.AdmissibleEvaluation

[Source](../../GRH/src/New/Seesaw/AdmissibleEvaluation.lean) · 212 lines in the indexed edition

```text
Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Denominator control under adjoints and conjugation; membership in the glued lattice.
Evaluated vacua are admissible translates of the neighbour-lattice vacuum, the sum τ_N.
```

**Imports**  [`New.Seesaw.MovedVacuumComb`](New.Seesaw.md#newseesawmovedvacuumcomb), [`New.Seesaw.EdgePair`](New.Seesaw.md#newseesawedgepair), [`New.Seesaw.NamesAtSplitLevel`](New.Seesaw.md#newseesawnamesatsplitlevel)

**Used by**  [`New.Seesaw.GoodDatumExists`](New.Seesaw.md#newseesawgooddatumexists)

## New.Seesaw.GoodDatumExists

[Source](../../GRH/src/New/Seesaw/GoodDatumExists.lean) · 133 lines in the indexed edition

```text
Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Constant terms of the chain's finite data are admissible sums with controlled
denominators. An invariant admissible combination yields a good datum computing the definite
chain.
```

**Imports**  [`New.Seesaw.AdmissibleEvaluation`](New.Seesaw.md#newseesawadmissibleevaluation), [`New.Seesaw.PairTensorData`](New.Seesaw.md#newseesawpairtensordata)

**Used by**  [`New.Seesaw.BesselGeneric`](New.Seesaw.md#newseesawbesselgeneric)

## New.Seesaw.BesselGeneric

[Source](../../GRH/src/New/Seesaw/BesselGeneric.lean) · 121 lines in the indexed edition

```text
Set-up for this proof: general results applied to the objects of this proof.

This file: Names for column coordinates and projection to rows on the data. Transformation law,
support and normal form of the Bessel seed of the Poincaré series.
```

**Imports**  [`New.Filling.FillingData`](New.Filling.md#newfillingfillingdata), [`New.Seesaw.GoodDatumExists`](New.Seesaw.md#newseesawgooddatumexists)

**Used by**  [`New.Filling.DegreeBounds`](New.Filling.md#newfillingdegreebounds), [`New.Rows.MonomialCoefficientVector`](New.Rows.md#newrowsmonomialcoefficientvector)

## New.Seesaw.LinesStep

[Source](../../GRH/src/New/Seesaw/LinesStep.lean) · 92 lines in the indexed edition

```text
Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Support of unfolded periods: lattice lines move at most one step per lift.
```

**Imports**  [`New.Seesaw.EdgePair`](New.Seesaw.md#newseesawedgepair), [`Lib.Weil.Periods.UnfoldingStep`](Lib.Weil.md#libweilperiodsunfoldingstep), [`New.Seesaw.EqualLinesOrbit`](New.Seesaw.md#newseesawequallinesorbit)

**Used by**  [`New.Seesaw.UnfoldingStages`](New.Seesaw.md#newseesawunfoldingstages)

## New.Seesaw.UnfoldingStages

[Source](../../GRH/src/New/Seesaw/UnfoldingStages.lean) · 111 lines in the indexed edition

```text
Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Function left after k unfoldings: coefficient of the definite chain; its support.
```

**Imports**  [`New.Columns.TwistedHeckeType`](New.Columns.md#newcolumnstwistedhecketype), [`New.Seesaw.StandardLatticeLevel`](New.Seesaw.md#newseesawstandardlatticelevel), [`New.Trace.LabelRigidity`](New.Trace.md#newtracelabelrigidity), [`New.Filling.FillingAdmissible`](New.Filling.md#newfillingfillingadmissible), [`New.Seesaw.LinesStep`](New.Seesaw.md#newseesawlinesstep)

**Used by**  [`New.Filling.FillingTheorem`](New.Filling.md#newfillingfillingtheorem)

## New.Seesaw.SeesawTheorem

[Source](../../GRH/src/New/Seesaw/SeesawTheorem.lean) · 137 lines in the indexed edition

```text
Seesaw identity for a chain of theta lifts. For ramified columns φ and every twist, the
restricted definite chain of lifts of φ, with data of controlled support and denominators, is a
non-zero constant, independent of φ and the twist, times the indefinite chain of lifts of the
Poincaré series of φ, with jets giving size and divisibility and the series giving the filling of
the rows. Transfer of a Bessel or Fourier–Jacobi period under one theta lift is known, locally and
globally. Related work: B. Wang, Global theta lifting and periods associated to nilpotent orbits,
2025; Gomez–Zhu, Local theta lifting of generalized Whittaker models, 2014; Gan–Ichino, The
Gross–Prasad conjecture and local theta correspondence, 2016.

Unfolded periods as finite sums with controlled denominators. Each period in the seesaw unfolding is
a constant times a finite sum over cosets of a small level, weighted by reciprocals of stabiliser
indices that divide powers of the norm of the twist's conductor, so the coefficients of the definite
chain get no new denominators away from the conductor. Periods on definite groups as finite coset
sums weighted by inverse stabiliser orders, used for integrality, are standard, and the prime-power
index is an elementary remark on pro-q groups. Related work: Gross, Algebraic modular forms, 1999;
Hsieh–Namikawa, Bessel periods and non-vanishing of Yoshida lifts modulo a prime, 2015; X. Zhang,
Non-vanishing mod p of theta lifts for (O(2n+1), Mp(4n)), 2022.

This file: Seesaw identity for the chain of lifts, by downward induction with finite cuts.
```

**Imports**  [`New.Filling.FillingTheorem`](New.Filling.md#newfillingfillingtheorem)

**Used by**  [`New.Endgame.ShortAndEnough`](New.Endgame.md#newendgameshortandenough)
