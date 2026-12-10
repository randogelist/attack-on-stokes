# WA07-H4 — Gowers range versus fluctuation-scale gap

Status: B-Tier correction / anti-inference.

## 1. What the 2026 theorems actually give

Matomaki--Radziwill--Shao--Tao--Teravainen, Higher uniformity of arithmetic
functions in short intervals II (Invent. Math. 244, 2026), prove for every
fixed A>0 an exceptional set of measure O_A(X log^{-A} X) outside which the
von-Mangoldt discrepancy from its model is bounded by H log^{-A} X for
H >= X^(1/3+epsilon).

Teravainen's 2026 quantitative all-interval theorem gives quasipolynomial
Gowers savings for H >= X^(5/8+epsilon). The later 3/5 all-interval theorem
improves the length exponent but is not, in its stated form, a replacement
for the arbitrary-log quantitative estimate.

## 2. WA07-H4 scale

The prime-side WA07 donor is

  primeWindowFourthCumulantPos(X,l)
    <= C X l / log^(4+delta)(2X/l)

in the optimized flexible form.

At the critical transition l ~ X^(1/2), the target size is

  X^(3/2) / log^(4+delta) X.

A pointwise discrepancy H/log^A X with H=l gives a fourth-power scale

  l^4 / log^(4A) X ~ X^2 / log^(4A) X.

No fixed A absorbs the missing polynomial factor X^(1/2).

The same dimensional obstruction occurs if one applies a generalized
von-Neumann bound to the full four-shift box and only inserts a fixed
logarithmic Gowers saving: the ambient shift volume is polynomially too large.

Therefore the published Gowers estimate does NOT by itself imply the WA07-H4
connected-fourth bound, even though its interval-length range overlaps or
contains the entire WA07 transition range.

## 3. Why Theorem 1.5 is also insufficient as stated

The 2026 paper's Hardy--Littlewood consequence with one averaging variable
proves an asymptotic for one scalar shift family (and fixed coefficient
variants). WA07's fourth cumulant expands over arbitrary d1,d2,d3,d4 <= l,
which is a genuinely multi-shift signed aggregate after translation.

Applying the theorem tuplewise and summing absolute errors would again destroy
the cancellation WA07 needs. No theorem in that statement supplies the
required signed four-shift aggregate at fluctuation scale.

## 4. Correct role of Gowers uniformity

The Gowers results remain relevant as a component of a future transport, but
a new bridge must exploit connected/Wick subtraction before paying for the
full shift volume.

Required bridge:

  QUANTITATIVE_GOWERS
  + EXACT MODEL/WICK SUBTRACTION
  + SIGNED MULTI-SHIFT AGGREGATION
  -> WA07-H4 CONNECTED FOURTH LOG RESERVE.

This bridge is not a mere reconnect to an already stated literature theorem.

## 5. Corrected status of QuantitativeGowersLongRangePort

The source proposition QuantitativeGowersLongRangePort should be classified
as an OPEN TRANSPORT TARGET.

It is stronger than the published quantitative Gowers theorem in exactly the
way needed to pass from mean/uniformity control to the centered fourth
fluctuation scale.

Consequently quantitativeGowersPort_and_transition_to_full is a valid receiver
theorem, but its hPort premise is not presently a literature-supplied theorem.

## 6. Strongest active upper leaf

The narrowest current upper research statement remains

  CriticalHighShellCenteredPairSumFlexibleLaw

equivalently: exists eta>0 such that the signed centered pair-sum energy is
<= C/[h log^(4+eta)(2h)].

The prime-side equivalent sufficient donor remains

  PrimeConnectedFourthFlexibleLogSaving.

Current literature calibrates this target and supplies important ingredients,
but does not close it.

## 7. Evidence boundary

No Montgomery or WA07 closure is claimed. This file corrects a dependency
classification and prevents promotion of a scale-mismatched Gowers theorem
into the WA07 proof chain.
