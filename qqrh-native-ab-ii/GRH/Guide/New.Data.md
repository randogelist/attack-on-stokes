# New.Data

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## New.Data.Different

[Source](../../GRH/src/New/Data/Different.lean) · 359 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Set-up for this proof: dictionaries between two encodings of the same objects.

This file: Parameters N₀, d; fields K, E; infinite places as a group; CM type. Dictionary between
places, Galois elements and residue classes; counts of all infinite places of E and of those
congruent to 1 modulo N₀. Permutation of infinite
places of E by an automorphism of ℂ over K. Roots of unity of K(ζ) are powers of ζ; the norm to K.
Different of K(ζ) over K and ℚ, monogenicity, imaginary generator, its size.
```

**Imports**  [`Lib.ClassField.Places.CyclotomicCharacter`](Lib.ClassField.md#libclassfieldplacescyclotomiccharacter), [`New.Endgame.PrimeError`](New.Endgame.md#newendgameprimeerror)

**Used by**  [`New.Data.WeilDataOfE`](New.Data.md#newdataweildataofe)

## New.Data.WeilDataOfE

[Source](../../GRH/src/New/Data/WeilDataOfE.lean) · 240 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: Decomposition of primes and Frobenius in a cyclotomic extension of an imaginary quadratic
field. Weil data for E: cyclotomic unit, idele of half the different, splitting character.
```

**Imports**  [`New.Data.Different`](New.Data.md#newdatadifferent), [`Lib.ClassField.HeckeCharacter.SplittingCharExists`](Lib.ClassField.md#libclassfieldheckecharactersplittingcharexists)

**Used by**  [`New.Curve.PeriodDefs`](New.Curve.md#newcurveperioddefs)

## New.Data.AdmissibleData

[Source](../../GRH/src/New/Data/AdmissibleData.lean) · 148 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: Record of admissible data; names for ranks, weights, the prime sum, the error budget and
the cost of one direction.
```

**Imports**  [`New.Curve.ConjugateGenerator`](New.Curve.md#newcurveconjugategenerator)

**Used by**  [`New.Data.Magnitudes`](New.Data.md#newdatamagnitudes), [`New.Curve.LiveSum`](New.Curve.md#newcurvelivesum)

## New.Data.Magnitudes

[Source](../../GRH/src/New/Data/Magnitudes.lean) · 210 lines in the indexed edition

```text
Set-up for this proof: size bookkeeping for the data of this proof.

This file: Logarithmic size calculus (upper and lower exponent bounds) for the parameters of the
data.
```

**Imports**  [`New.Data.AdmissibleData`](New.Data.md#newdataadmissibledata)

**Used by**  [`New.Data.Weights`](New.Data.md#newdataweights)

## New.Data.Weights

[Source](../../GRH/src/New/Data/Weights.lean) · 52 lines in the indexed edition

```text
Set-up for this proof: size bookkeeping for the data of this proof.

This file: Size comparisons among nominal weights and weights of the lifts.
```

**Imports**  [`New.Data.Magnitudes`](New.Data.md#newdatamagnitudes)

**Used by**  [`New.Seesaw.IndexTypes`](New.Seesaw.md#newseesawindextypes), [`New.Curve.DepthPairs`](New.Curve.md#newcurvedepthpairs), [`New.Selmer.DeterminantBound`](New.Selmer.md#newselmerdeterminantbound)

## New.Data.DataExist

[Source](../../GRH/src/New/Data/DataExist.lean) · 101 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Known result: Behrend's construction for several equations at once. Here all ratios up to a given
bound are avoided at once, in a coset of a cyclic group seen through a homomorphism, with the
explicit count of points on a sphere. Source: Shapira, Behrend-type constructions for sets of linear
equations, Acta Arith. 2006, Thm 1 (after Behrend, PNAS 32, 1946).

This file: Admissible data exist for large x; Behrend sets and class-group pigeonhole as inputs.
```

**Imports**  [`New.Endgame.OneSidedCriterion`](New.Endgame.md#newendgameonesidedcriterion), [`New.Seesaw.IndexTypes`](New.Seesaw.md#newseesawindextypes)

**Used by**  [`QQRH_PartA.Combined`](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## New.Data.ChosenPlaceLevels

[Source](../../GRH/src/New/Data/ChosenPlaceLevels.lean) · 95 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: Chosen places above g, the integer `Data.chosenGroupOrder`, principal level, trivial
stabilisers, sizes.
```

**Imports**  [`Lib.Shimura.IntegralModel.NeatLevel`](Lib.Shimura.md#libshimuraintegralmodelneatlevel), [`New.Seesaw.IndexTypes`](New.Seesaw.md#newseesawindextypes), [`Lib.SiegelWeil.Formula.SiegelWeilFormula`](Lib.SiegelWeil.md#libsiegelweilformulasiegelweilformula)

**Used by**  [`New.Columns.ColumnDefs`](New.Columns.md#newcolumnscolumndefs)
