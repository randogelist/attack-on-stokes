# WA07-H — single sign-free pair-complexity donor

Status: B-Tier structured sufficient donor.

## 1. Combined complexity

Define

  C_pair(Y,h)
    = M_collision(Y,h) + L_Schur(Y,h),

where

  M_collision

is the maximum exact pair-sum fibre cardinality, and

  L_Schur

is the maximum absolute off-diagonal sinc-kernel row mass.

Source:

  PairComplexityPowerSaving_uncompiled.lean.

## 2. Finite energy bound

The two finite estimates are

  ExactCollisionEnergy <= M_collision * V_h^2,

and the Schur target

  |NonzeroMixing| <= L_Schur * V_h^2.

Since Wick subtraction is favorable, these give

  CenteredPairEnergy
    <= C_pair(Y,h) * V_h^2.

The first inequality is already prepared as a theorem body.
The second is isolated as `NonzeroMixingSchurBound` and remains finite proof
work, not number-theoretic research.

## 3. Power-saving consequence

Classical multiplicity-aware zero counting supplies

  V_h << log^2(2h)/h.

If for some fixed delta>0

  C_pair(Y,h) << h^(1-delta),

then

  [h max(0,CenteredPairEnergy)]^(1/4)
    << log(2h) h^(-delta/4).

The dyadic sum beginning at H therefore satisfies

  sum_j log(2^(j+1)H) (2^j H)^(-delta/4)
    << H^(-delta/4)(log H + O_delta(1))
    = o((log H)^2).

Hence this single pair-complexity power saving implies

  CriticalHighShellExactPairDiniLaw.

## 4. Interpretation

This route avoids both:

  * complete Sidon/pair-sum rigidity;
  * signed center-phase cancellation.

It permits growing exact collision fibres and estimates nonzero mixing
absolutely. The price is a genuine polynomial improvement in the local
pair-sum geometry.

Accordingly it is a stronger but more geometric donor than the semantic
signed Dini leaf.

## 5. Relation to current literature

Ordinary zero counting gives only schematic Schur growth h polylog h, and
global zero additive energy controls an average quadruple count rather than
the maximum fibre/row quantities used here.

So current literature does not supply the required sublinear power law.

The value of this normal form is diagnostic: any future theorem giving
uniform local pair-sum crowding with a fixed power saving would close the
entire upper WA07 sector without needing delicate signed cancellation.

## 6. Evidence boundary

`CriticalHighShellPairComplexityPowerSaving` is an open structured donor.
It is not the semantic minimum and is not known for actual zeta zeros.
No native work pass or Montgomery closure is claimed.
