# New.Columns

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## New.Columns.ColumnDefs

[Source](../../GRH/src/New/Columns/ColumnDefs.lean) · 98 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: the primes of E dividing π; the levels on the spaces X_j; columns, that is, algebraic
forms on X_0 (not the columns of a Young diagram, nor `IsColumn`); branching and restriction from
X_m to Y_m.
```

**Imports**  [`New.Curve.DepthPairs`](New.Curve.md#newcurvedepthpairs), [`New.Exchange.LValueRatio`](New.Exchange.md#newexchangelvalueratio), [`New.Seesaw.NamesAtSplitLevel`](New.Seesaw.md#newseesawnamesatsplitlevel), [`New.Curve.IntegralVacuum`](New.Curve.md#newcurveintegralvacuum), [`New.Data.ChosenPlaceLevels`](New.Data.md#newdatachosenplacelevels)

**Used by**  [`New.Trace.GoodIdempotent`](New.Trace.md#newtracegoodidempotent), [`New.Columns.SizeEstimates`](New.Columns.md#newcolumnssizeestimates), [`New.Exchange.CrudeModularData`](New.Exchange.md#newexchangecrudemodulardata)

## New.Columns.SizeEstimates

[Source](../../GRH/src/New/Columns/SizeEstimates.lean) · 99 lines in the indexed edition

```text
Set-up for this proof: size bookkeeping for the data of this proof.

Part of: Divisibility of the chain of theta lifts at each prime (see New.Columns.LocalStatement).

This file: Size bookkeeping: row lengths, factorial sizes, class counts, sum of allowed losses.
```

**Imports**  [`New.Core.ClassCountBound`](New.Core.md#newcoreclasscountbound), [`New.Columns.ColumnDefs`](New.Columns.md#newcolumnscolumndefs)

**Used by**  [`New.Rows.LineArithmetic`](New.Rows.md#newrowslinearithmetic), [`New.Columns.LocalStatement`](New.Columns.md#newcolumnslocalstatement), [`New.Rows.GluedFormTheta`](New.Rows.md#newrowsgluedformtheta)

## New.Columns.JetExponentBound

[Source](../../GRH/src/New/Columns/JetExponentBound.lean) · 216 lines in the indexed edition

```text
Part of: Scaled Hecke operators repair divisibility at inert primes pairing tops (see
New.Columns.LocalStatement).

Part of: Divisibility of the chain of theta lifts at each prime (see New.Columns.LocalStatement).

This file: Marked primes at inert p: orders of -p, parity, balance; scaled Hecke operator. Sum of
jet exponents along the chain is at least gain minus error.
```

**Imports**  [`New.Exchange.CrudeModularData`](New.Exchange.md#newexchangecrudemodulardata)

**Used by**  [`New.Columns.ChainValuation`](New.Columns.md#newcolumnschainvaluation)

## New.Columns.ChainValuation

[Source](../../GRH/src/New/Columns/ChainValuation.lean) · 330 lines in the indexed edition

```text
Also holds known results stated on this proof's data: Integral group-ring elements interpolating
twisted Hecke L-values, with norm relations (known result; see New.Selmer.ValueFamilies).

Part of: Short columns span; size of all conjugates of the chain (see New.Columns.LocalStatement).

This file: Determinant theta class sum: twist-free expansion and norm relation on adding a place.
Short integral algebraic forms span; ramified columns have nearly full dimension. Record of a good
finite datum: support, integrality, invariance, shape at N. The chain as a sum over classes;
good data are standard at p. Valuation gains of single lifts add along the chain with modified
data.
```

**Imports**  [`New.Trace.GoodIdempotent`](New.Trace.md#newtracegoodidempotent), [`New.Columns.JetExponentBound`](New.Columns.md#newcolumnsjetexponentbound), [`New.Rows.MemberKernels`](New.Rows.md#newrowsmemberkernels)

**Used by**  [`New.Seesaw.PairTensorData`](New.Seesaw.md#newseesawpairtensordata), [`New.Seesaw.LiftCharacters`](New.Seesaw.md#newseesawliftcharacters)

## New.Columns.TwistedHeckeType

[Source](../../GRH/src/New/Columns/TwistedHeckeType.lean) · 220 lines in the indexed edition

```text
A Frobenius-twisted Hecke operator has small elementary divisors. An integrally scaled Hecke
operator above p, on forms at tops linked in a circle by Frobenius and conjugation, has elementary
divisors of small mean exponent outside a small share, so using it once per theta lift to keep
divisibility when the partner of a top is a top costs little index. Integral scalings of Hecke
operators and, for GL(2) over Q and regular p, slopes of T_p of at most about k/(p+1) are known.
Related work: Arsovski, Limiting measures of supersingularities, 2019; Liu–Truong–Xiao–Zhao, Slopes
of modular forms and geometry of eigencurves, 2023; Fakhruddin–Pilloni, Hecke operators and the
coherent cohomology of Shimura varieties, 2021.

Trading denominators at the level prime for a column operator. On columns ramified at the level
prime N, a chain of lifts whose data have denominator N equals a scalar of controlled denominator
times a chain with data given mod N, applied after a power of a Gauss-sum-weighted Hecke operator at
N, so the chain loses little divisibility at N on a submodule of small index. Hecke-type operators
passing through a theta lift, for data with ramified characters at a split prime, are known. Related
work: Z. Liu, Test Schwartz functions at p for theta lifts of Hida families, 2025; Rallis,
Langlands' functoriality and the Weil representation, 1982.

This file: Valuation at N of character factors and of data given modulo N. Chain with denominators N
equals scalar times chain mod N after Gauss-sum operator. Valuation of the restricted chain at the
level prime N on a submodule. Scaled Hecke operator on algebraic forms has elementary divisors of
small mean exponent.
```

**Imports**  [`New.TwistedHecke.ElementaryDivisors`](New.TwistedHecke.md#newtwistedheckeelementarydivisors), [`New.Seesaw.LiftCharacters`](New.Seesaw.md#newseesawliftcharacters)

**Used by**  [`New.Columns.MarkedPrimeType`](New.Columns.md#newcolumnsmarkedprimetype), [`New.Seesaw.UnfoldingStages`](New.Seesaw.md#newseesawunfoldingstages)

## New.Columns.MarkedPrimeType

[Source](../../GRH/src/New/Columns/MarkedPrimeType.lean) · 64 lines in the indexed edition

```text
Part of: Scaled Hecke operators repair divisibility at inert primes pairing tops (see
New.Columns.LocalStatement).

This file: Scaled Hecke operator at a marked prime has image of small index on columns.
```

**Imports**  [`New.Columns.TwistedHeckeType`](New.Columns.md#newcolumnstwistedhecketype)

**Used by**  [`New.Columns.LocalStatement`](New.Columns.md#newcolumnslocalstatement)

## New.Columns.LocalStatement

[Source](../../GRH/src/New/Columns/LocalStatement.lean) · 279 lines in the indexed edition

```text
Scaled Hecke operators repair divisibility at inert primes pairing tops. Each lift may lose
divisibility at an inert prime p pairing two tops, but outside a sparse set of p the chain regains
the predicted power of p, up to about one lift's loss, on the image of scaled Hecke operators above
p applied once per lift, and this image has small index once enlarged by a p-power multiple of all
columns. Hecke operators passing through theta lifts, p-power scaling by weight and p-adapted lifts
at ordinary p are known. Related work: Rallis, Langlands' functoriality and the Weil representation,
1982; V. Lafforgue, Estimées pour les valuations p-adiques des valeurs propres des opérateurs de
Hecke, 2011; Z. Liu, Test Schwartz functions at p for theta lifts of Hida families, arXiv
2510.21644, 2025.

Divisibility of the chain of theta lifts at each prime. For each prime p and twist of conductor
prime to p, the chain is divisible by the predicted power of p, less an error, on a submodule of the
ramified columns whose index has mean exponent at most that error, and the errors times log p have a
small sum, which gives the divisibility side of the product formula. The p-integrality of single
theta lifts is known. Related work: X. Zhang, Non-vanishing mod p of theta lifts for
(O(2n+1),Mp(4n)), 2022; Berger, Arithmetic properties of similitude theta lifts, 2009; Prasanna,
Integrality of a ratio of Petersson norms, 2006.

Short columns span, and the size of all conjugates of the chain. Columns ramified at the level prime
N have nearly full dimension and are spanned by forms integral at all primes with all conjugates
small, and the untwisted chain of lifts enlarges squared norms of all conjugates by at most an
explicit factor, which gives the size side of the product formula. Algebraic modular forms as values
on lattice classes and short lattice bases are known. Related work: Gross, Algebraic modular forms,
1999; Greenberg–Voight, Lattice methods for algebraic modular forms on classical groups, 2014;
Minkowski, Mahler, short lattice bases (geometry of numbers).

This file: Scaled Hecke operator passes the chain; divisibility on its image at non-split primes.
Explicit bound for all conjugates of the untwisted chain of lifts. Chain of lifts is divisible by
predicted p-power on a submodule of small index.
```

**Imports**  [`New.Columns.SizeEstimates`](New.Columns.md#newcolumnssizeestimates), [`New.Columns.MarkedPrimeType`](New.Columns.md#newcolumnsmarkedprimetype)

**Used by**  [`New.Endgame.ShortAndEnough`](New.Endgame.md#newendgameshortandenough)
