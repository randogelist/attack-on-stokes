# WA07-H — sublinear exact pair-collision multiplicity donor

Status: B-Tier structured sufficient donor.
Parent semantic leaf: CriticalHighShellExactCollisionDiniLaw.

## 1. Collision multiplicity

For one canonical fourth-wavelet shell let

  M(Y,h)

be the maximum number of ordered pairs P=(i,j) having the same pair-sum
frequency gamma_i+gamma_j.

Prepared source:

  PairCollisionMultiplicity_uncompiled.lean

defines `upperFourthCollisionMultiplicity` and proves the finite estimate

  ExactCollisionEnergy
    <= M(Y,h) * V_h^2,

where

  V_h = sum_i a_i^2

is the canonical coefficient-square mass.

The proof uses only 2ab <= a^2+b^2 and the same row/column fibre-cardinality
bound. No pair-sum rigidity is assumed.

## 2. Classical square-mass input

The multiplicity-aware zero-count support gives

  V_h << log^2(2h)/h.

Hence

  ExactCollisionEnergy
    << M(Y,h) log^4(2h)/h^2.

After subtracting the safe Wick model, the positive exact-collision excess is
certainly no larger than this upper bound.

The shell's exact-collision Dini cost is therefore

  c_exact(Y,h)
    << [h M(Y,h) log^4(2h)/h^2]^(1/4)
    =  M(Y,h)^(1/4) log(2h) / h^(1/4).

## 3. Simple sufficient power law

Suppose for some fixed delta>0

  M(Y,h) << h^(1-delta)

uniformly on the active dyadic fourth-wavelet grid.

Then

  c_exact(Y,h)
    << log(2h) h^(-delta/4).

For h_j=2^j H, the dyadic sum is geometrically convergent:

  sum_j log(2h_j) h_j^(-delta/4)
    << H^(-delta/4)(log H + O_delta(1))
    = o((log H)^2).

Therefore

  CriticalHighShellCollisionMultiplicityPowerSaving
  + CriticalHighShellSquareMassLaw
    -> CriticalHighShellExactCollisionDiniLaw.

The final arrow is theoremic dyadic summation/asymptotics and remains to be
formalized in Lean.

## 4. Strength comparison

Pair-sum rigidity gives

  M(Y,h) <= 2

and is therefore a much stronger sufficient donor.

The new donor allows collision classes growing almost linearly in h, with any
fixed power saving. Thus exact additive relations need not disappear.

Hierarchy:

  CanonicalCriticalZeroPairSumRigid
    -> bounded collision multiplicity
    -> sublinear-power collision multiplicity
    -> exact-collision Dini.

The reverse implications are not claimed.

## 5. More exact threshold

The power law is only a clean explicit sufficient condition. The actual
multiplicity condition consumed by the receiver is the Dini summability

  sum_(active dyadic h)
    M(Y,h)^(1/4) log(2h) / h^(1/4)
      = o((log H)^2).

This can hold even without a uniform fixed power saving.

Accordingly the semantic upper root remains `CriticalHighShellExactPairDiniLaw`;
collision multiplicity is an upstream structured donor only.

## 6. Number-theoretic interpretation

`M(Y,h)` is a weighted-free additive representation statistic of the actual
critical-line ordinates: it measures the largest fibre of

  (gamma_i,gamma_j) -> gamma_i+gamma_j.

Thus the exact-collision problem is weaker than proving the ordinates form a
Sidon set. A future additive-energy theorem could feed this donor without
establishing rational/linear independence.

## 7. Evidence boundary

The finite energy <= multiplicity * V_h^2 inequality is prepared source.
The sublinear multiplicity law is unproved for actual zeta zeros, and the
dyadic asymptotic bridge is source/paper work pending formalization.
No Montgomery closure or native evidence promotion is claimed.
