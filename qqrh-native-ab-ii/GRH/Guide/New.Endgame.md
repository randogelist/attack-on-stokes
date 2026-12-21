# New.Endgame

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## New.Endgame.PrimeError

[Source](../../GRH/src/New/Endgame/PrimeError.lean) · 100 lines in the indexed edition

```text
The remainder `primeError` written as an exact finite prime sum. For an integer a and 0 < z ≤ a,
the normalised error at z in the class 1 mod M equals the sum over ν ≤ a, ν ≡ 1, of
Λ(ν)(1−χ_K(ν))(a/ν − a/z)₊, divided by a, less log z/φ(M) and a constant. This standard rewriting of
a weighted prime sum in a residue class as an exact finite identity turns the divisibility sums
∑ λ(ν)(a/ν − a/z)₊ over ν ≤ a into `primeError` at a single z ≤ a. Related work: Davenport,
Multiplicative Number Theory.

Part of: One-sided bound for non-split primes gives a zero-free half-plane (see
New.Endgame.OneSidedCriterion).

This file: Weighted non-split prime sums; their Mellin transform has poles at zeros of
L-functions.
```

**Imports**  [`Lib.Analytic.Landau.PolarLandau`](Lib.Analytic.md#libanalyticlandaupolarlandau)

**Used by**  [`New.Endgame.OneSidedCriterion`](New.Endgame.md#newendgameonesidedcriterion), [`New.Data.Different`](New.Data.md#newdatadifferent)

## New.Endgame.OneSidedCriterion

[Source](../../GRH/src/New/Endgame/OneSidedCriterion.lean) · 84 lines in the indexed edition

```text
A good second scale in every long window. If E and E' are O(e^v) and their transforms
∫E(v)e^((1−s)v)dv continue with no pole in Re s ≥ 1, then for large t and any X in [0, e^t] some u
in [t, t²] has E(u) − X E'(u) ≤ e^(−t), which replaces a pointwise prime number theorem in
progressions when the second scale of (⋆) is chosen. Localised one-sided bounds and sign changes for
prime-sum errors are known. Related work: Pintz, On the sign changes of π(x) − li(x), 1976–78;
Kaczorowski, On sign-changes in the remainder-term of the prime-number formula, 1984.

One-sided bound for non-split primes gives a zero-free half-plane. If β > 1/2 and, for every prime d
of a unit class mod M forcing d ≡ 7 mod 8, the normalised error at x in the weighted count of
primes ≡ 1 mod M not split in Q(√−d) is eventually ≤ x^(β−1), then L(s,χ) has no zero in Re s > β
for χ mod M, and this takes (⋆) to GRH. It is known that a one-sided bound for a weighted sum over
primes 1 mod q gives a zero-free half-plane if there are no real zeros. Related work: M. Suzuki, On
variants of Chebyshev's conjecture, arXiv 2411.07436, 2024; Montgomery–Vaughan, Multiplicative
Number Theory I, §15.1–15.2, 2007; Landau, Über einen Satz von Tschebyschef, 1905.

This file: One-sided bound gives a zero-free half-plane; small value in every long window.
```

**Imports**  [`New.Endgame.PrimeError`](New.Endgame.md#newendgameprimeerror), [`Lib.Analytic.QuadraticTwist.ZeroFreeTwist`](Lib.Analytic.md#libanalyticquadratictwistzerofreetwist)

**Used by**  [`New.Data.DataExist`](New.Data.md#newdatadataexist)

## New.Endgame.ShortAndEnough

[Source](../../GRH/src/New/Endgame/ShortAndEnough.lean) · 168 lines in the indexed edition

```text
Choice of the level prime. The level is a prime N, found in a short window, whose logarithm is
within a small error of the total excess of the lifts' size over their expected divisibility, per
unit of order. This standard choice of data by an explicit formula makes the level pay these
excesses, so the size bound for the chain is the main amount minus the prime sum, up to a small
error.

Part of: The inequality (⋆): upper bound for weighted non-split primes (see New.Main).

This file: Theorem A (`Data.short_forms`: projected Poincaré series of integral forms have small
lifts and small index), Theorem B (`Data.enough_forms`: few translates nearly span), the remainder
as prime sums. N itself is `Data.N` (New.Seesaw.IndexTypes).
```

**Imports**  [`New.Columns.LocalStatement`](New.Columns.md#newcolumnslocalstatement), [`New.Rows.RowVolume`](New.Rows.md#newrowsrowvolume), [`New.Seesaw.SeesawTheorem`](New.Seesaw.md#newseesawseesawtheorem)

**Used by**  [`New.Endgame.LongForms`](New.Endgame.md#newendgamelongforms)

## New.Endgame.LongForms

[Source](../../GRH/src/New/Endgame/LongForms.lean) · 89 lines in the indexed edition

```text
Part of: The inequality (⋆): upper bound for weighted non-split primes (see New.Main).

This file: Theorem C (`Data.integral_forms_long`: a lower bound for the covolume of the lifts of an
almost spanning family of small index), and the family given by Theorems A and B.
```

**Imports**  [`New.Exchange.CrudeRows`](New.Exchange.md#newexchangecruderows), [`New.Endgame.ShortAndEnough`](New.Endgame.md#newendgameshortandenough), [`New.Selmer.FitTwistsExist`](New.Selmer.md#newselmerfittwistsexist), [`New.Rows.LiftVolumeHeight`](New.Rows.md#newrowsliftvolumeheight)

**Used by**  [`QQRH_PartA.Combined`](../../qqrh-part-a/QQRH_PartA/Combined.lean)
